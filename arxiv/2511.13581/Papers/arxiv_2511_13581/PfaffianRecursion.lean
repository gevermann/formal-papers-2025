module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.HubbardStratonovich
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Majorana Quadratic Evolutions, Four-Point Wick's Theorem, and Han–Wan–Yao Pfaffian Recursion

Formalizes Section 5.1 (Theorem 5.1, eqs. 3.2, 5.6nn, and the Han–Wan–Yao Pfaffian recursion) plus
the exact four-point Majorana Wick's theorem of Lehmann (2025), *Thermodynamics of the Fermi-Hubbard
Model through Stochastic Calculus and Girsanov Transformation* (`arXiv:2511.13581v1`).

## Main definitions
* `majoranaQuadRaw`: quadratic Majorana operator $H = \frac{1}{4}\sum_{x,y} h_{xy} a_x a_y$
  without the factor of $i$ (eq. 3.2).
* `fockEvolution`, `thermoEvolution`, `fockPartition`: products of exponentials
  $\prod_\ell e^{-H_\ell}$, thermodynamic evolution matrix $U_k = \prod_\ell e^{-h_\ell}
  \in \mathrm{SO}(4|\Gamma|, \mathbb{C})$ (eq. 5.6nn), and partition function
  $Z_k = \mathrm{Tr}_{\mathcal{F}}(\prod_\ell e^{-H_\ell})$.
* `majoranaTwoPt`, `majoranaCorrMat`: two-point Majorana expectation $\langle a_x a_y \rangle_k$
  and skew-symmetric correlation matrix $G_k = \langle a a^T \rangle_k - I$.
* `majoranaEquiv`, `blockIdxEquiv`, `blockMat`, `blockPfaffian`: canonical indexing bijections and
  block Pfaffian $\mathrm{Pf}\begin{pmatrix} A & -I \\ I & B \end{pmatrix}$.
* `matSinh`, `matCosh`, `matTanh`: matrix hyperbolic functions.

## Main results
* `neg_majoranaQuadRaw_comm`, `exp_majoranaQuadRaw_conj`, `fockEvolution_mul_majoranaOp`:
  exact Bogoliubov–Majorana conjugation action of quadratic fermion evolutions.
* `thermoEvolution_mul_transpose`, `det_thermoEvolution`: $U_k \in \mathrm{SO}(4|\Gamma|,
  \mathbb{C})$.
* `theorem_5_1_twoPt`, `theorem_5_1_corrMat`, `majoranaCorrMat_transpose`: Theorem 5.1 (part 1),
  $G_k = 2(I + U_k)^{-1} - I = (I - U_k)(I + U_k)^{-1}$ and $G_k^T = -G_k$.
* `majoranaFourPt_wick`: exact four-point Majorana Wick's theorem for all index quadruples.
* `blockPfaffian_zero_right`, `blockPfaffian_sq`: normalization and determinant-square formula for
  block Pfaffians.
* `fockPartition_sq_eq_det`: unconditional identity $Z_k^2 = \det(I + U_k)$.
* `theorem_5_1_pfaffian_recursion`: Theorem 5.1 (part 2), Han–Wan–Yao Pfaffian recursion for $Z_k$.
-/

@[expose] public section

namespace Papers.arxiv_2511_13581

open scoped Matrix
open Filter Topology

section MatrixExpCalculus

private lemma skew_diag_zero {ι : Type*} {M : Matrix ι ι ℂ} (hM : Mᵀ = -M) (i : ι) :
    M i i = 0 := by
  have h := congr_fun (congr_fun hM i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * M i i = 0)).resolve_left two_ne_zero

private lemma trace_eq_zero_of_skew {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : Mᵀ = -M) :
    Matrix.trace M = 0 :=
  Finset.sum_eq_zero fun i _ ↦ skew_diag_zero hM i

private lemma exp_smul_mul_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℂ) (M : Matrix ι ι ℂ) :
    NormedSpace.exp (a • M) * NormedSpace.exp (b • M) = NormedSpace.exp ((a + b) • M) := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left a).smul_right b), add_smul]

private lemma exp_mul_exp_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl M).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

private lemma exp_neg_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl M).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

private lemma hasDerivAt_exp_smul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (t : ℂ) (i j : ι) :
    HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • M) i j) ((NormedSpace.exp (t • M) * M) i j) t := by
  open scoped Matrix.Norms.Operator in
  let proj : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact proj.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const M t)

private lemma hasDerivAt_det_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} {t : ℂ}
    (hA : ∀ i j, HasDerivAt (fun z ↦ A z i j) (A' i j) t) :
    HasDerivAt (fun z ↦ (A z).det) (Matrix.trace (Matrix.adjugate (A t) * A')) t := by
  have hfn : (fun z ↦ (A z).det) =
      fun z ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A z (σ i) i := by
    funext z; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  have hd : HasDerivAt
      (fun z ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A z (σ i) i)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ j : ι, (∏ i ∈ Finset.univ.erase j, A t (σ i) i) * A' (σ j) j) t := by
    refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    simpa [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd fun i _ ↦ hA (σ i) i).const_mul (Equiv.Perm.sign σ : ℂ)
  rw [hfn]
  refine hd.congr_deriv ?_
  have hswap : (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ j : ι, (∏ i ∈ Finset.univ.erase j, A t (σ i) i) * A' (σ j) j) =
      ∑ j : ι, ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ((∏ i ∈ Finset.univ.erase j, A t (σ i) i) * A' (σ j) j) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hupd : ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ((∏ i ∈ Finset.univ.erase j, A t (σ i) i) * A' (σ j) j) =
      ((A t).updateCol j (fun i ↦ A' i j)).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (A t).updateCol j (fun k ↦ A' k j) (σ i) i)
      (Finset.mem_univ j), mul_comm (∏ i ∈ Finset.univ.erase j, A t (σ i) i)]
    congr 1
    · simp [Matrix.updateCol_self]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  rw [hupd]
  exact congr_fun (Matrix.cramer_eq_adjugate_mulVec (A t) (fun i ↦ A' i j)) j

private lemma hasDerivAt_det_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} {t : ℂ}
    (hA : ∀ i j, HasDerivAt (fun z ↦ A z i j) (A' i j) t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun z ↦ (A z).det) ((A t).det * Matrix.trace ((A t)⁻¹ * A')) t := by
  refine (hasDerivAt_det_entrywise hA).congr_deriv ?_
  have hadj : Matrix.adjugate (A t) = (A t).det • (A t)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Jacobi's determinant-exponential identity $\det(\exp M) = \exp(\mathrm{Tr}\,M)$ over
$\mathbb{C}$. -/
theorem det_exp_eq_exp_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (NormedSpace.exp M).det = Complex.exp (Matrix.trace M) := by
  let g : ℂ → ℂ := fun z ↦ (NormedSpace.exp (z • M)).det * Complex.exp (-(z * Matrix.trace M))
  have hg_deriv : ∀ z : ℂ, HasDerivAt g 0 z := by
    intro z
    have hdet_ne : (NormedSpace.exp (z • M)).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (z • M))).ne_zero
    have hd1 : HasDerivAt (fun w ↦ (NormedSpace.exp (w • M)).det)
        ((NormedSpace.exp (z • M)).det * Matrix.trace M) z := by
      refine (hasDerivAt_det_of_ne_zero (hasDerivAt_exp_smul_entry M z) hdet_ne).congr_deriv ?_
      rw [← Matrix.mul_assoc, ← Matrix.exp_neg, exp_neg_mul_exp, Matrix.one_mul]
    have hd2 : HasDerivAt (fun w ↦ Complex.exp (-(w * Matrix.trace M)))
        (Complex.exp (-(z * Matrix.trace M)) * (-Matrix.trace M)) z := by
      simpa [one_mul] using ((hasDerivAt_id z).mul_const (Matrix.trace M)).neg.cexp
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hconst : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hg_deriv z).differentiableAt)
      (fun z ↦ (hg_deriv z).deriv) 1 0
  simp only [g, one_smul, one_mul, zero_smul, zero_mul, neg_zero, NormedSpace.exp_zero,
    Matrix.det_one, Complex.exp_zero, mul_one] at hconst
  calc (NormedSpace.exp M).det
      = (NormedSpace.exp M).det * Complex.exp (-Matrix.trace M) * Complex.exp (Matrix.trace M) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (Matrix.trace M) := by rw [hconst, one_mul]

private lemma det_exp_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : Mᵀ = -M) : (NormedSpace.exp M).det = 1 := by
  rw [det_exp_eq_exp_trace, trace_eq_zero_of_skew hM, Complex.exp_zero]

private lemma exp_neg_mul_transpose_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : Mᵀ = -M) :
    NormedSpace.exp (-M) * (NormedSpace.exp (-M))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_neg, hM, neg_neg, exp_neg_mul_exp]

private lemma mul_eq_one_comm_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = 1) : B * A = 1 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, h, Matrix.det_one]))
  rw [(Matrix.inv_eq_right_inv h).symm, Matrix.nonsing_inv_mul _ hu]

/-- Skew-symmetry of $G = 2(I + U)^{-1} - I$ for any complex orthogonal matrix $U$ with
$\det(I + U) \ne 0$. -/
theorem cayley_skew_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U * Uᵀ = 1) (hdet : (1 + U).det ≠ 0) :
    ((2 : ℂ) • (1 + U)⁻¹ - 1)ᵀ = -((2 : ℂ) • (1 + U)⁻¹ - 1) := by
  have hu : IsUnit (1 + U).det := isUnit_iff_ne_zero.mpr hdet
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm_mat hU
  have htr_inv : ((1 + U)⁻¹)ᵀ = (1 + U)⁻¹ * U := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one]
    exact Matrix.inv_eq_right_inv <| by
      calc (1 + Uᵀ) * ((1 + U)⁻¹ * U)
          = (Uᵀ * (1 + U)) * ((1 + U)⁻¹ * U) := by
            rw [Matrix.mul_add, Matrix.mul_one, hU', add_comm]
        _ = Uᵀ * ((1 + U) * (1 + U)⁻¹) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, hU']
  have hadd : (1 + U)⁻¹ * U + (1 + U)⁻¹ = 1 := by
    calc (1 + U)⁻¹ * U + (1 + U)⁻¹
        = (1 + U)⁻¹ * (1 + U) := by rw [Matrix.mul_add, Matrix.mul_one, add_comm]
      _ = 1 := Matrix.nonsing_inv_mul _ hu
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, htr_inv]
  ext x y
  have hxy := congr_fun (congr_fun hadd x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul] at hxy ⊢
  linear_combination 2 * hxy

private lemma differentiable_matrix_mul_entry {ι : Type*} [Fintype ι]
    {A B : ℂ → Matrix ι ι ℂ}
    (hA : ∀ i j, Differentiable ℂ (fun z ↦ A z i j))
    (hB : ∀ i j, Differentiable ℂ (fun z ↦ B z i j)) (i j : ι) :
    Differentiable ℂ (fun z ↦ (A z * B z) i j) := by
  have hfn : (fun z ↦ (A z * B z) i j) = fun z ↦ ∑ k : ι, A z i k * B z k j := by
    funext z; simp [Matrix.mul_apply]
  rw [hfn]
  exact Differentiable.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma differentiable_det_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} (hA : ∀ i j, Differentiable ℂ (fun z ↦ A z i j)) :
    Differentiable ℂ (fun z ↦ (A z).det) := fun z ↦
  (hasDerivAt_det_entrywise (A := A) (A' := Matrix.of fun i j ↦ deriv (fun w ↦ A w i j) z)
    (fun i j ↦ (hA i j z).hasDerivAt)).differentiableAt

private lemma differentiable_trace_entrywise {ι : Type*} [Fintype ι]
    {A : ℂ → Matrix ι ι ℂ} (hA : ∀ i j, Differentiable ℂ (fun z ↦ A z i j)) :
    Differentiable ℂ (fun z ↦ Matrix.trace (A z)) :=
  Differentiable.fun_sum fun i _ ↦ hA i i

private lemma differentiable_pfaffian_entrywise :
    ∀ {m : ℕ} {A : ℂ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      (∀ i j, Differentiable ℂ (fun z ↦ A z i j)) →
      Differentiable ℂ (fun z ↦ (A z).pfaffian)
  | 0, _, _ => by simp [Matrix.pfaffian_zero_dim]
  | m + 1, A, hA => by
    have hfn : (fun z ↦ (A z).pfaffian) =
        fun z ↦ ∑ j : Fin (2 * m + 1), (-1 : ℂ) ^ (j : ℕ) * A z 0 j.succ *
          ((A z).submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian :=
      funext fun z ↦ Matrix.pfaffian_succ m (A z)
    rw [hfn]
    exact Differentiable.fun_sum fun j _ ↦
      ((hA 0 j.succ).const_mul _).mul (differentiable_pfaffian_entrywise fun _ _ ↦ hA _ _)

private lemma hasDerivAt_list_exp_prod_entry {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (l : List (Matrix ι ι ℂ)) (t : ℂ) (i j : ι),
      HasDerivAt
        (fun z : ℂ ↦ (l.map fun A ↦ NormedSpace.exp (z • A)).prod i j)
        ((∑ k : Fin l.length,
          ((l.take k).map fun A ↦ NormedSpace.exp (t • A)).prod * l[k] *
          ((l.drop k).map fun A ↦ NormedSpace.exp (t • A)).prod) i j) t
  | [], t, i, j => by simpa using hasDerivAt_const t ((1 : Matrix ι ι ℂ) i j)
  | A :: rest, t, i, j => by
    have hhead : ∀ r s, HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A) r s)
        ((A * NormedSpace.exp (t • A)) r s) t := fun r s ↦ by
      have hcomm : NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) := by
        open scoped Matrix.Norms.Operator in
        exact ((Commute.refl A).smul_left t).exp_left.eq
      exact (hasDerivAt_exp_smul_entry A t r s).congr_deriv (by rw [hcomm])
    have htail := fun r s ↦ hasDerivAt_list_exp_prod_entry rest t r s
    have hprod := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ (hhead i r).mul (htail r j)
    have hfn : (fun z : ℂ ↦ ((A :: rest).map fun B ↦ NormedSpace.exp (z • B)).prod i j) =
        fun z : ℂ ↦ ∑ r : ι, NormedSpace.exp (z • A) i r *
          (rest.map fun B ↦ NormedSpace.exp (z • B)).prod r j := by
      funext z; simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    rw [hfn]
    refine hprod.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    change (A * NormedSpace.exp (t • A) *
          (rest.map fun B ↦ NormedSpace.exp (t • B)).prod) i j +
        (NormedSpace.exp (t • A) * ∑ k : Fin rest.length,
          ((rest.take k).map fun B ↦ NormedSpace.exp (t • B)).prod * rest[k] *
          ((rest.drop k).map fun B ↦ NormedSpace.exp (t • B)).prod) i j = _
    rw [← Matrix.add_apply, Matrix.mul_sum]
    refine congr_fun (congr_fun ?_ i) j
    let f : Fin (rest.length + 1) → Matrix ι ι ℂ := fun k ↦
      (((A :: rest).take k).map fun B ↦ NormedSpace.exp (t • B)).prod * (A :: rest)[k] *
      (((A :: rest).drop k).map fun B ↦ NormedSpace.exp (t • B)).prod
    change _ = ∑ k : Fin (rest.length + 1), f k
    rw [Fin.sum_univ_succ]
    simp [f, Matrix.mul_assoc]

end MatrixExpCalculus

/-! ### Part 1: Majorana Quadratic Operators and Exponential Conjugation (eqs. 3.2, 5.6nn) -/

section MajoranaQuadraticEvolution

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

/-- Majorana quadratic operator without the factor of $i$:
$H = \frac{1}{4}\sum_{x, y} h_{xy} a_x a_y$. -/
noncomputable def majoranaQuadRaw (h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : FockMat Γ :=
  (4⁻¹ : ℂ) • ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ, h x y • (majoranaOp x * majoranaOp y)

theorem majoranaQuadRaw_def (h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    majoranaQuadRaw h =
      (4⁻¹ : ℂ) • ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
        h x y • (majoranaOp x * majoranaOp y) := rfl

private lemma majoranaQuad_eq_sum (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    majoranaQuad M =
      (Complex.I / 4) • ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
        M x y • (majoranaOp x * majoranaOp y) := rfl

/-- Relation between `majoranaQuad` ($\frac{i}{4} a^T M a$) and `majoranaQuadRaw`
($\frac{1}{4} a^T h a$). -/
theorem majoranaQuad_eq_majoranaQuadRaw (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    majoranaQuad M = majoranaQuadRaw (Complex.I • M) := by
  rw [majoranaQuad_eq_sum, majoranaQuadRaw_def]
  simp_rw [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_smul]; congr 1; ring

theorem majoranaQuadRaw_smul (c : ℂ) (h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    majoranaQuadRaw (c • h) = c • majoranaQuadRaw h := by
  rw [majoranaQuadRaw_def, majoranaQuadRaw_def]
  simp_rw [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_smul, smul_smul, mul_comm]

theorem majoranaQuadRaw_add (h₁ h₂ : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    majoranaQuadRaw (h₁ + h₂) = majoranaQuadRaw h₁ + majoranaQuadRaw h₂ := by
  simp only [majoranaQuadRaw_def, Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

theorem majoranaQuadRaw_zero : majoranaQuadRaw (Γ := Γ) 0 = 0 := by
  simp [majoranaQuadRaw_def]

private lemma majorana_triple_comm (u v x : MajoranaIdx Γ) :
    majoranaOp u * majoranaOp v * majoranaOp x - majoranaOp x * (majoranaOp u * majoranaOp v) =
      (if v = x then (2 : ℂ) else 0) • majoranaOp u -
        (if u = x then (2 : ℂ) else 0) • majoranaOp v := by
  have hvx := eq_sub_of_add_eq (majoranaOp_clifford v x)
  have hux := eq_sub_of_add_eq (majoranaOp_clifford u x)
  calc majoranaOp u * majoranaOp v * majoranaOp x - majoranaOp x * (majoranaOp u * majoranaOp v)
      = majoranaOp u * (majoranaOp v * majoranaOp x) -
          majoranaOp x * majoranaOp u * majoranaOp v := by simp only [mul_assoc]
    _ = (if v = x then (2 : ℂ) else 0) • majoranaOp u -
          (majoranaOp u * majoranaOp x) * majoranaOp v -
          majoranaOp x * majoranaOp u * majoranaOp v := by
        rw [hvx]; simp only [mul_sub, mul_smul_comm, mul_one, mul_assoc]
    _ = _ := by rw [hux]; simp only [sub_mul, smul_mul_assoc, one_mul]; abel

/-- Commutator $[-H, a_x] = \sum_y h_{xy} a_y$ for $H = \frac{1}{4}\sum h_{uv} a_u a_v$ with
skew-symmetric $h^T = -h$. -/
theorem neg_majoranaQuadRaw_comm {h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ}
    (hh : hᵀ = -h) (x : MajoranaIdx Γ) :
    (-majoranaQuadRaw h) * majoranaOp x - majoranaOp x * (-majoranaQuadRaw h) =
      ∑ y : MajoranaIdx Γ, h x y • majoranaOp y := by
  have hcomm : majoranaQuadRaw h * majoranaOp x - majoranaOp x * majoranaQuadRaw h =
      -∑ y : MajoranaIdx Γ, h x y • majoranaOp y := by
    rw [majoranaQuadRaw_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hinner : ∀ u : MajoranaIdx Γ,
        (∑ v : MajoranaIdx Γ, h u v • (majoranaOp u * majoranaOp v)) * majoranaOp x -
          majoranaOp x * (∑ v : MajoranaIdx Γ, h u v • (majoranaOp u * majoranaOp v)) =
        (2 * h u x) • majoranaOp u -
          (if u = x then (2 : ℂ) else 0) • ∑ v : MajoranaIdx Γ, h u v • majoranaOp v := by
      intro u
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ v : MajoranaIdx Γ,
          (h u v • (majoranaOp u * majoranaOp v)) * majoranaOp x -
            majoranaOp x * (h u v • (majoranaOp u * majoranaOp v)) =
          (if v = x then (2 * h u v) else 0) • majoranaOp u -
            (if u = x then (2 : ℂ) else 0) • (h u v • majoranaOp v) := fun v ↦ by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, majorana_triple_comm, smul_sub, smul_smul,
          smul_smul, smul_smul]
        by_cases hv : v = x <;> by_cases hu : u = x <;> simp [hv, hu, mul_comm]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, Finset.sum_sub_distrib]
    have hpart1 : ∑ u : MajoranaIdx Γ, (2 * h u x) • majoranaOp u =
        -((2 : ℂ) • ∑ u : MajoranaIdx Γ, h x u • majoranaOp u) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hux : h u x = -h x u := by simpa using congr_fun (congr_fun hh x) u
      rw [hux, mul_neg, neg_smul, smul_smul]
    have hpart2 : ∑ u : MajoranaIdx Γ,
        (if u = x then (2 : ℂ) else 0) • ∑ v : MajoranaIdx Γ, h u v • majoranaOp v =
        (2 : ℂ) • ∑ v : MajoranaIdx Γ, h x v • majoranaOp v := by simp [ite_smul]
    rw [hpart1, hpart2, ← neg_smul, ← sub_smul, smul_smul]
    norm_num
  calc (-majoranaQuadRaw h) * majoranaOp x - majoranaOp x * (-majoranaQuadRaw h)
      = -(majoranaQuadRaw h * majoranaOp x - majoranaOp x * majoranaQuadRaw h) := by
        simp only [neg_mul, mul_neg]; abel
    _ = ∑ y : MajoranaIdx Γ, h x y • majoranaOp y := by rw [hcomm, neg_neg]

/-- Single-step Bogoliubov–Majorana conjugation:
$e^{-H} a_x e^{H} = \sum_y (e^h)_{xy} a_y$ for $H = \frac{1}{4}\sum h_{uv} a_u a_v$ with
$h^T = -h$. -/
theorem exp_majoranaQuadRaw_conj {h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ}
    (hh : hᵀ = -h) (x : MajoranaIdx Γ) :
    NormedSpace.exp (-majoranaQuadRaw h) * majoranaOp x *
        NormedSpace.exp (majoranaQuadRaw h) =
      ∑ y : MajoranaIdx Γ, NormedSpace.exp h x y • majoranaOp y := by
  let H : FockMat Γ := majoranaQuadRaw h
  let g : ℂ → FockMat Γ := fun t ↦ ∑ y : MajoranaIdx Γ, NormedSpace.exp (t • h) x y • majoranaOp y
  let ψ : ℂ → FockMat Γ := fun t ↦ NormedSpace.exp (t • H) * g t * NormedSpace.exp (t • (-H))
  have hψ_const : ψ 1 = ψ 0 := by
    open scoped Matrix.Norms.Operator in
    have hψ_deriv : ∀ t : ℂ, HasDerivAt ψ 0 t := by
      intro t
      have hE1 := hasDerivAt_exp_smul_const H t
      have hE2 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • (-H)))
          ((-H) * NormedSpace.exp (t • (-H))) t := by
        have hcomm : NormedSpace.exp (t • (-H)) * (-H) = (-H) * NormedSpace.exp (t • (-H)) :=
          ((Commute.refl (-H)).smul_left t).exp_left.eq
        exact (hasDerivAt_exp_smul_const (-H) t).congr_deriv hcomm
      have hg : HasDerivAt g
          (∑ y : MajoranaIdx Γ, (NormedSpace.exp (t • h) * h) x y • majoranaOp y) t :=
        HasDerivAt.fun_sum fun y _ ↦ (hasDerivAt_exp_smul_entry h t x y).smul_const (majoranaOp y)
      refine ((hE1.fun_mul hg).fun_mul hE2).congr_deriv ?_
      have hcomm_sum : H * g t + g t * (-H) =
          -(∑ y : MajoranaIdx Γ, (NormedSpace.exp (t • h) * h) x y • majoranaOp y) := by
        rw [show H * g t + g t * (-H) = -((-H) * g t - g t * (-H)) by
          simp only [neg_mul, mul_neg]; abel]
        congr 1
        have hcomm_y : ∀ y : MajoranaIdx Γ,
            (-H) * majoranaOp y - majoranaOp y * (-H) =
              ∑ z : MajoranaIdx Γ, h y z • majoranaOp z := neg_majoranaQuadRaw_comm hh
        simp only [g, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          mul_smul_comm, smul_mul_assoc, ← smul_sub, hcomm_y,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
      have hmid : H * g t +
          (∑ y : MajoranaIdx Γ, (NormedSpace.exp (t • h) * h) x y • majoranaOp y) +
          g t * (-H) = 0 := by
        rw [show H * g t + (∑ y, (NormedSpace.exp (t • h) * h) x y • majoranaOp y) + g t * (-H) =
          (H * g t + g t * (-H)) + ∑ y, (NormedSpace.exp (t • h) * h) x y • majoranaOp y by abel,
          hcomm_sum, neg_add_cancel]
      calc (NormedSpace.exp (t • H) * H * g t +
            NormedSpace.exp (t • H) *
              ∑ y, (NormedSpace.exp (t • h) * h) x y • majoranaOp y) *
              NormedSpace.exp (t • (-H)) +
            NormedSpace.exp (t • H) * g t * ((-H) * NormedSpace.exp (t • (-H)))
          = NormedSpace.exp (t • H) * (H * g t +
              (∑ y, (NormedSpace.exp (t • h) * h) x y • majoranaOp y) +
              g t * (-H)) * NormedSpace.exp (t • (-H)) := by
            simp only [mul_add, add_mul, mul_assoc]
        _ = 0 := by rw [hmid, mul_zero, zero_mul]
    exact is_const_of_deriv_eq_zero (fun t ↦ (hψ_deriv t).differentiableAt)
      (fun t ↦ (hψ_deriv t).deriv) 1 0
  have hψ0 : ψ 0 = majoranaOp x := by
    simp [ψ, g, NormedSpace.exp_zero, Matrix.one_apply, ite_smul]
  have hψ1 : NormedSpace.exp H * g 1 * NormedSpace.exp (-H) = majoranaOp x := by
    simpa [ψ, one_smul] using hψ_const.trans hψ0
  calc NormedSpace.exp (-H) * majoranaOp x * NormedSpace.exp H
      = (NormedSpace.exp (-H) * NormedSpace.exp H) * g 1 *
          (NormedSpace.exp (-H) * NormedSpace.exp H) := by rw [← hψ1]; simp only [mul_assoc]
    _ = ∑ y : MajoranaIdx Γ, NormedSpace.exp h x y • majoranaOp y := by
        rw [exp_neg_mul_exp, one_mul, mul_one]; simp [g]

/-- Product of Fock-space quadratic evolutions $\prod_{\ell=1}^k e^{-H_\ell}$. -/
noncomputable def fockEvolution (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) :
    FockMat Γ :=
  (hs.map fun h ↦ NormedSpace.exp (-majoranaQuadRaw h)).prod

/-- Thermodynamic evolution matrix $U_k = \prod_{\ell=1}^k e^{-h_\ell}
\in \mathrm{SO}(4|\Gamma|, \mathbb{C})$. -/
noncomputable def thermoEvolution (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  (hs.map fun h ↦ NormedSpace.exp (-h)).prod

/-- Fock-space partition function $Z_k = \mathrm{Tr}_{\mathcal{F}}(\prod_{\ell=1}^k e^{-H_\ell})$.
-/
noncomputable def fockPartition (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) : ℂ :=
  Matrix.trace (fockEvolution hs)

theorem fockEvolution_nil : fockEvolution (Γ := Γ) [] = 1 := rfl
theorem thermoEvolution_nil : thermoEvolution (Γ := Γ) [] = 1 := rfl
theorem fockPartition_nil : fockPartition (Γ := Γ) [] = (4 : ℂ) ^ Fintype.card Γ := fock_trace_one

theorem fockEvolution_cons (h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)
    (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) :
    fockEvolution (h :: hs) = NormedSpace.exp (-majoranaQuadRaw h) * fockEvolution hs := rfl

theorem thermoEvolution_cons (h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)
    (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) :
    thermoEvolution (h :: hs) = NormedSpace.exp (-h) * thermoEvolution hs := rfl

theorem fockEvolution_append (hs₁ hs₂ : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) :
    fockEvolution (hs₁ ++ hs₂) = fockEvolution hs₁ * fockEvolution hs₂ := by simp [fockEvolution]

theorem thermoEvolution_append (hs₁ hs₂ : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) :
    thermoEvolution (hs₁ ++ hs₂) = thermoEvolution hs₁ * thermoEvolution hs₂ := by
  simp [thermoEvolution]

/-- Complex orthogonality $U_k U_k^T = I$ of the thermodynamic evolution matrix. -/
theorem thermoEvolution_mul_transpose :
    ∀ {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)},
      (∀ h ∈ hs, hᵀ = -h) → thermoEvolution hs * (thermoEvolution hs)ᵀ = 1
  | [], _ => by simp [thermoEvolution]
  | h :: hs, hskew => by
    have ih := thermoEvolution_mul_transpose (fun h' hh' ↦ hskew h' (List.mem_cons_of_mem h hh'))
    rw [thermoEvolution_cons, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (thermoEvolution hs), ih, Matrix.one_mul]
    exact exp_neg_mul_transpose_of_skew (hskew h (List.mem_cons_self ..))

/-- Complex orthogonality $U_k^T U_k = I$. -/
theorem thermoEvolution_transpose_mul {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)}
    (hskew : ∀ h ∈ hs, hᵀ = -h) :
    (thermoEvolution hs)ᵀ * thermoEvolution hs = 1 :=
  mul_eq_one_comm_mat (thermoEvolution_mul_transpose hskew)

/-- Unit determinant $\det(U_k) = 1$, establishing $U_k \in \mathrm{SO}(4|\Gamma|, \mathbb{C})$. -/
theorem det_thermoEvolution :
    ∀ {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)},
      (∀ h ∈ hs, hᵀ = -h) → (thermoEvolution hs).det = 1
  | [], _ => by simp [thermoEvolution]
  | h :: hs, hskew => by
    have hh : (-h)ᵀ = -(-h) := by rw [Matrix.transpose_neg, hskew h (List.mem_cons_self ..)]
    have ih := det_thermoEvolution (fun h' hh' ↦ hskew h' (List.mem_cons_of_mem h hh'))
    rw [thermoEvolution_cons, Matrix.det_mul, det_exp_of_skew hh, ih, one_mul]

/-- Multi-step Bogoliubov–Majorana conjugation:
$W_k a_x = \left(\sum_y (U_k^T)_{xy} a_y\right) W_k$. -/
theorem fockEvolution_mul_majoranaOp :
    ∀ {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)},
      (∀ h ∈ hs, hᵀ = -h) → ∀ x : MajoranaIdx Γ,
        fockEvolution hs * majoranaOp x =
          (∑ y : MajoranaIdx Γ, (thermoEvolution hs)ᵀ x y • majoranaOp y) * fockEvolution hs
  | [], _, x => by simp [fockEvolution, thermoEvolution, Matrix.one_apply, ite_smul]
  | h :: hs, hskew, x => by
    have hh : hᵀ = -h := hskew h (List.mem_cons_self ..)
    have ih := fockEvolution_mul_majoranaOp (fun h' hh' ↦ hskew h' (List.mem_cons_of_mem h hh'))
    have hstep : ∀ y : MajoranaIdx Γ,
        NormedSpace.exp (-majoranaQuadRaw h) * majoranaOp y =
          (∑ z : MajoranaIdx Γ, (NormedSpace.exp (-h))ᵀ y z • majoranaOp z) *
            NormedSpace.exp (-majoranaQuadRaw h) := fun y ↦ by
      have htr : (NormedSpace.exp (-h))ᵀ = NormedSpace.exp h := by
        rw [← Matrix.exp_transpose, Matrix.transpose_neg, hh, neg_neg]
      rw [htr, ← exp_majoranaQuadRaw_conj hh y, Matrix.mul_assoc, exp_mul_exp_neg, Matrix.mul_one]
    rw [fockEvolution_cons, thermoEvolution_cons, Matrix.transpose_mul, Matrix.mul_assoc, ih x,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, hstep, ← smul_mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]

end MajoranaQuadraticEvolution

/-! ### Part 2: Two-Point Green's Function (Theorem 5.1 Part 1) and Exact 4-Point Wick's Theorem -/

section TwoPointAndWick

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

private noncomputable def majoranaTwoPtRaw
    (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  Matrix.of fun x y ↦ Matrix.trace (majoranaOp x * majoranaOp y * fockEvolution hs)

private lemma one_add_thermoEvolution_mul_twoPtRaw
    {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)} (hskew : ∀ h ∈ hs, hᵀ = -h) :
    (1 + thermoEvolution hs) * majoranaTwoPtRaw hs = (2 * fockPartition hs) • 1 := by
  have hT : (1 + (thermoEvolution hs)ᵀ) * majoranaTwoPtRaw hs =
      (2 * fockPartition hs) • (thermoEvolution hs)ᵀ := by
    ext x y
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hcyc : majoranaTwoPtRaw hs x y =
        ∑ u : MajoranaIdx Γ, (thermoEvolution hs)ᵀ x u *
          Matrix.trace (majoranaOp y * majoranaOp u * fockEvolution hs) := by
      change Matrix.trace (majoranaOp x * majoranaOp y * fockEvolution hs) = _
      rw [Matrix.mul_assoc (majoranaOp x), Matrix.trace_mul_comm (majoranaOp x),
        Matrix.mul_assoc (majoranaOp y), fockEvolution_mul_majoranaOp hskew x,
        ← Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    have hcliff : ∀ u : MajoranaIdx Γ,
        Matrix.trace (majoranaOp y * majoranaOp u * fockEvolution hs) =
          (if y = u then (2 : ℂ) else 0) * fockPartition hs - majoranaTwoPtRaw hs u y := fun u ↦ by
      rw [eq_sub_of_add_eq (majoranaOp_clifford y u), sub_mul, smul_mul_assoc, Matrix.one_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]; rfl
    simp_rw [hcliff, mul_sub, Finset.sum_sub_distrib] at hcyc
    have hdiag : ∑ u : MajoranaIdx Γ,
        (thermoEvolution hs)ᵀ x u * ((if y = u then (2 : ℂ) else 0) * fockPartition hs) =
        2 * fockPartition hs * (thermoEvolution hs)ᵀ x y := by
      rw [Finset.sum_eq_single y]
      · simp; ring
      · intro u _ huy; simp [huy.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [hdiag] at hcyc
    linear_combination hcyc
  calc (1 + thermoEvolution hs) * majoranaTwoPtRaw hs
      = (thermoEvolution hs * (1 + (thermoEvolution hs)ᵀ)) * majoranaTwoPtRaw hs := by
        rw [Matrix.mul_add, Matrix.mul_one, thermoEvolution_mul_transpose hskew, add_comm]
    _ = thermoEvolution hs * ((1 + (thermoEvolution hs)ᵀ) * majoranaTwoPtRaw hs) :=
        Matrix.mul_assoc _ _ _
    _ = (2 * fockPartition hs) • 1 := by
        rw [hT, Matrix.mul_smul, thermoEvolution_mul_transpose hskew]

/-- Two-point Majorana expectation
$\langle a_x a_y \rangle_k = \mathrm{Tr}_{\mathcal{F}}(a_x a_y \prod_\ell e^{-H_\ell}) / Z_k$. -/
noncomputable def majoranaTwoPt (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ))
    (x y : MajoranaIdx Γ) : ℂ :=
  Matrix.trace (majoranaOp x * majoranaOp y * fockEvolution hs) / fockPartition hs

/-- Skew-symmetric Majorana correlation matrix $G_k = \langle a a^T \rangle_k - I$. -/
noncomputable def majoranaCorrMat (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  Matrix.of (majoranaTwoPt hs) - 1

theorem majoranaCorrMat_diag {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)}
    (hZ : fockPartition hs ≠ 0) (x : MajoranaIdx Γ) :
    majoranaCorrMat hs x x = 0 := by
  have h1 : majoranaTwoPt hs x x = 1 := by
    rw [majoranaTwoPt, majoranaOp_sq, Matrix.one_mul]
    exact div_self hZ
  simp [majoranaCorrMat, h1]

theorem majoranaCorrMat_offDiag (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ))
    {x y : MajoranaIdx Γ} (hxy : x ≠ y) :
    majoranaCorrMat hs x y = majoranaTwoPt hs x y := by
  simp [majoranaCorrMat, hxy]

/-- Two-point Majorana matrix identity $\langle a a^T \rangle_k = 2(I + U_k)^{-1}$ whenever
$Z_k \ne 0$ and $\det(I + U_k) \ne 0$. -/
theorem theorem_5_1_twoPt {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)}
    (hskew : ∀ h ∈ hs, hᵀ = -h) (hZ : fockPartition hs ≠ 0)
    (hdet : (1 + thermoEvolution hs).det ≠ 0) :
    Matrix.of (majoranaTwoPt hs) = (2 : ℂ) • (1 + thermoEvolution hs)⁻¹ := by
  have hM : majoranaTwoPtRaw hs = fockPartition hs • Matrix.of (majoranaTwoPt hs) := by
    ext x y; simp [majoranaTwoPtRaw, majoranaTwoPt, mul_div_cancel₀ _ hZ]
  have heq := one_add_thermoEvolution_mul_twoPtRaw hskew
  rw [hM, Matrix.mul_smul, show (2 * fockPartition hs : ℂ) • (1 : Matrix _ _ ℂ) =
    fockPartition hs • ((2 : ℂ) • 1) by rw [smul_smul, mul_comm]] at heq
  have h1 : (1 + thermoEvolution hs) * Matrix.of (majoranaTwoPt hs) = (2 : ℂ) • 1 :=
    smul_right_injective _ hZ heq
  have hu : IsUnit (1 + thermoEvolution hs).det := isUnit_iff_ne_zero.mpr hdet
  calc Matrix.of (majoranaTwoPt hs)
      = (1 + thermoEvolution hs)⁻¹ * ((1 + thermoEvolution hs) * Matrix.of (majoranaTwoPt hs)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = (2 : ℂ) • (1 + thermoEvolution hs)⁻¹ := by rw [h1, Matrix.mul_smul, Matrix.mul_one]

/-- Cayley formula for the Majorana correlation matrix:
$G_k = 2(I + U_k)^{-1} - I = (I - U_k)(I + U_k)^{-1}$ whenever $Z_k \ne 0$ and
$\det(I + U_k) \ne 0$. -/
theorem theorem_5_1_corrMat {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)}
    (hskew : ∀ h ∈ hs, hᵀ = -h) (hZ : fockPartition hs ≠ 0)
    (hdet : (1 + thermoEvolution hs).det ≠ 0) :
    majoranaCorrMat hs = (2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1 ∧
    majoranaCorrMat hs = (1 - thermoEvolution hs) * (1 + thermoEvolution hs)⁻¹ := by
  have htwo := theorem_5_1_twoPt hskew hZ hdet
  have hu : IsUnit (1 + thermoEvolution hs).det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨by rw [majoranaCorrMat, htwo], ?_⟩
  rw [majoranaCorrMat, htwo, show (1 - thermoEvolution hs) =
      (2 : ℂ) • 1 - (1 + thermoEvolution hs) by ext x y; simp [two_smul],
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]

theorem majoranaCorrMat_transpose {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)}
    (hskew : ∀ h ∈ hs, hᵀ = -h) (hZ : fockPartition hs ≠ 0)
    (hdet : (1 + thermoEvolution hs).det ≠ 0) :
    (majoranaCorrMat hs)ᵀ = -majoranaCorrMat hs := by
  rw [(theorem_5_1_corrMat hskew hZ hdet).1]
  exact cayley_skew_of_orth (thermoEvolution_mul_transpose hskew) hdet

/-- Exact four-point Majorana Wick identity: for any skew-symmetric evolution list `hs` with
$Z_k \ne 0$ and $\det(I + U_k) \ne 0$, and for *all* Majorana indices $w, x, y, z$ (distinct or
equal),
$$\langle a_w a_x a_y a_z \rangle_k =
\langle a_w a_x \rangle_k \langle a_y a_z \rangle_k -
\langle a_w a_y \rangle_k \langle a_x a_z \rangle_k +
\langle a_w a_z \rangle_k \langle a_x a_y \rangle_k.$$ -/
theorem majoranaFourPt_wick {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)}
    (hskew : ∀ h ∈ hs, hᵀ = -h) (hZ : fockPartition hs ≠ 0)
    (hdet : (1 + thermoEvolution hs).det ≠ 0) (w x y z : MajoranaIdx Γ) :
    Matrix.trace (majoranaOp w * majoranaOp x * majoranaOp y * majoranaOp z * fockEvolution hs) /
        fockPartition hs =
      majoranaTwoPt hs w x * majoranaTwoPt hs y z -
      majoranaTwoPt hs w y * majoranaTwoPt hs x z +
      majoranaTwoPt hs w z * majoranaTwoPt hs x y := by
  let v : MajoranaIdx Γ → ℂ := fun u ↦
    Matrix.trace (majoranaOp u * majoranaOp x * majoranaOp y * majoranaOp z * fockEvolution hs) /
      fockPartition hs
  have hswap4 : ∀ u : MajoranaIdx Γ,
      majoranaOp x * majoranaOp y * majoranaOp z * majoranaOp u =
        (if z = u then (2 : ℂ) else 0) • (majoranaOp x * majoranaOp y) -
        (if y = u then (2 : ℂ) else 0) • (majoranaOp x * majoranaOp z) +
        (if x = u then (2 : ℂ) else 0) • (majoranaOp y * majoranaOp z) -
        majoranaOp u * majoranaOp x * majoranaOp y * majoranaOp z := fun u ↦ by
    have hzu := eq_sub_of_add_eq (majoranaOp_clifford z u)
    have hyu := eq_sub_of_add_eq (majoranaOp_clifford y u)
    have hxu := eq_sub_of_add_eq (majoranaOp_clifford x u)
    calc majoranaOp x * majoranaOp y * majoranaOp z * majoranaOp u
        = majoranaOp x * majoranaOp y * (majoranaOp z * majoranaOp u) := by simp only [mul_assoc]
      _ = (if z = u then (2 : ℂ) else 0) • (majoranaOp x * majoranaOp y) -
            majoranaOp x * (majoranaOp y * majoranaOp u) * majoranaOp z := by
          rw [hzu]; simp only [mul_sub, mul_smul_comm, mul_one, mul_assoc]
      _ = (if z = u then (2 : ℂ) else 0) • (majoranaOp x * majoranaOp y) -
            (if y = u then (2 : ℂ) else 0) • (majoranaOp x * majoranaOp z) +
            (majoranaOp x * majoranaOp u) * majoranaOp y * majoranaOp z := by
          rw [hyu]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
            mul_assoc]; abel
      _ = _ := by rw [hxu]; simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc]; abel
  have hT_vec : (1 + (thermoEvolution hs)ᵀ) *ᵥ v =
      fun r ↦ (2 : ℂ) * ((thermoEvolution hs)ᵀ r x * majoranaTwoPt hs y z -
        (thermoEvolution hs)ᵀ r y * majoranaTwoPt hs x z +
        (thermoEvolution hs)ᵀ r z * majoranaTwoPt hs x y) := by
    ext r
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hcyc : v r = ∑ u : MajoranaIdx Γ, (thermoEvolution hs)ᵀ r u *
        (Matrix.trace (majoranaOp x * majoranaOp y * majoranaOp z * majoranaOp u *
          fockEvolution hs) / fockPartition hs) := by
      have htr : Matrix.trace (majoranaOp r * majoranaOp x * majoranaOp y * majoranaOp z *
            fockEvolution hs) =
          ∑ u : MajoranaIdx Γ, (thermoEvolution hs)ᵀ r u *
            Matrix.trace (majoranaOp x * majoranaOp y * majoranaOp z * majoranaOp u *
              fockEvolution hs) := by
        rw [show majoranaOp r * majoranaOp x * majoranaOp y * majoranaOp z * fockEvolution hs =
              majoranaOp r * (majoranaOp x * majoranaOp y * majoranaOp z * fockEvolution hs) by
            simp only [mul_assoc], Matrix.trace_mul_comm (majoranaOp r),
          show majoranaOp x * majoranaOp y * majoranaOp z * fockEvolution hs * majoranaOp r =
              majoranaOp x * majoranaOp y * majoranaOp z * (fockEvolution hs * majoranaOp r) by
            simp only [mul_assoc], fockEvolution_mul_majoranaOp hskew r,
          ← Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      change _ / fockPartition hs = _
      rw [htr, Finset.sum_div]
      exact Finset.sum_congr rfl fun u _ ↦ mul_div_assoc _ _ _
    have htr4 : ∀ u : MajoranaIdx Γ,
        Matrix.trace (majoranaOp x * majoranaOp y * majoranaOp z * majoranaOp u *
          fockEvolution hs) / fockPartition hs =
        (if z = u then (2 : ℂ) else 0) * majoranaTwoPt hs x y -
        (if y = u then (2 : ℂ) else 0) * majoranaTwoPt hs x z +
        (if x = u then (2 : ℂ) else 0) * majoranaTwoPt hs y z - v u := fun u ↦ by
      rw [hswap4 u, sub_mul, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      simp only [sub_div, add_div, mul_div_assoc, majoranaTwoPt, v]
    have hsum_ite : ∀ (p : MajoranaIdx Γ) (c : ℂ),
        ∑ u : MajoranaIdx Γ, (thermoEvolution hs)ᵀ r u * ((if p = u then (2 : ℂ) else 0) * c) =
          2 * (thermoEvolution hs)ᵀ r p * c := fun p c ↦ by
      rw [Finset.sum_eq_single p]
      · simp; ring
      · intro u _ hup; simp [hup.symm]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hsplit : ∑ u : MajoranaIdx Γ, (thermoEvolution hs)ᵀ r u *
          ((if z = u then (2 : ℂ) else 0) * majoranaTwoPt hs x y -
           (if y = u then (2 : ℂ) else 0) * majoranaTwoPt hs x z +
           (if x = u then (2 : ℂ) else 0) * majoranaTwoPt hs y z - v u) =
        2 * (thermoEvolution hs)ᵀ r z * majoranaTwoPt hs x y -
        2 * (thermoEvolution hs)ᵀ r y * majoranaTwoPt hs x z +
        2 * (thermoEvolution hs)ᵀ r x * majoranaTwoPt hs y z -
        ∑ u : MajoranaIdx Γ, (thermoEvolution hs)ᵀ r u * v u := by
      have hexp : ∀ u : MajoranaIdx Γ,
          (thermoEvolution hs)ᵀ r u *
            ((if z = u then (2 : ℂ) else 0) * majoranaTwoPt hs x y -
             (if y = u then (2 : ℂ) else 0) * majoranaTwoPt hs x z +
             (if x = u then (2 : ℂ) else 0) * majoranaTwoPt hs y z - v u) =
          (thermoEvolution hs)ᵀ r u * ((if z = u then (2 : ℂ) else 0) * majoranaTwoPt hs x y) -
          (thermoEvolution hs)ᵀ r u * ((if y = u then (2 : ℂ) else 0) * majoranaTwoPt hs x z) +
          (thermoEvolution hs)ᵀ r u * ((if x = u then (2 : ℂ) else 0) * majoranaTwoPt hs y z) -
          (thermoEvolution hs)ᵀ r u * v u := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum_ite z, hsum_ite y, hsum_ite x]
    simp_rw [htr4] at hcyc
    rw [hsplit] at hcyc
    linear_combination hcyc
  have hU_vec : (1 + thermoEvolution hs) *ᵥ v =
      fun r ↦ (2 : ℂ) * ((if r = x then (1 : ℂ) else 0) * majoranaTwoPt hs y z -
        (if r = y then (1 : ℂ) else 0) * majoranaTwoPt hs x z +
        (if r = z then (1 : ℂ) else 0) * majoranaTwoPt hs x y) := by
    have hmul : thermoEvolution hs *ᵥ ((1 + (thermoEvolution hs)ᵀ) *ᵥ v) =
        (1 + thermoEvolution hs) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_one,
        thermoEvolution_mul_transpose hskew, add_comm]
    rw [← hmul, hT_vec]
    ext r
    simp only [Matrix.mulVec, dotProduct]
    have hpick : ∀ p : MajoranaIdx Γ,
        ∑ u : MajoranaIdx Γ, thermoEvolution hs r u * (thermoEvolution hs)ᵀ u p =
          if r = p then (1 : ℂ) else 0 := fun p ↦ by
      have h := congr_fun (congr_fun (thermoEvolution_mul_transpose hskew) r) p
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hexp : ∀ u : MajoranaIdx Γ,
        thermoEvolution hs r u *
            (2 * ((thermoEvolution hs)ᵀ u x * majoranaTwoPt hs y z -
              (thermoEvolution hs)ᵀ u y * majoranaTwoPt hs x z +
              (thermoEvolution hs)ᵀ u z * majoranaTwoPt hs x y)) =
        (2 * majoranaTwoPt hs y z) * (thermoEvolution hs r u * (thermoEvolution hs)ᵀ u x) -
        (2 * majoranaTwoPt hs x z) * (thermoEvolution hs r u * (thermoEvolution hs)ᵀ u y) +
        (2 * majoranaTwoPt hs x y) * (thermoEvolution hs r u * (thermoEvolution hs)ᵀ u z) :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpick]
    ring
  have hu : IsUnit (1 + thermoEvolution hs).det := isUnit_iff_ne_zero.mpr hdet
  have hv : v = (1 + thermoEvolution hs)⁻¹ *ᵥ ((1 + thermoEvolution hs) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have htwo := theorem_5_1_twoPt hskew hZ hdet
  have hinv_pick : ∀ p : MajoranaIdx Γ,
      ∑ r : MajoranaIdx Γ, (1 + thermoEvolution hs)⁻¹ w r *
          (if r = p then (1 : ℂ) else 0) = (2⁻¹ : ℂ) * majoranaTwoPt hs w p := fun p ↦ by
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, mul_one]
      have h := congr_fun (congr_fun htwo w) p
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at h
      linear_combination (2⁻¹ : ℂ) * h.symm
    · intro r _ hrp; simp [hrp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hw := congr_fun hv w
  rw [hU_vec] at hw
  change v w = _
  rw [hw]
  simp only [Matrix.mulVec, dotProduct]
  have hexp : ∀ r : MajoranaIdx Γ,
      (1 + thermoEvolution hs)⁻¹ w r *
          (2 * ((if r = x then (1 : ℂ) else 0) * majoranaTwoPt hs y z -
            (if r = y then (1 : ℂ) else 0) * majoranaTwoPt hs x z +
            (if r = z then (1 : ℂ) else 0) * majoranaTwoPt hs x y)) =
      (2 * majoranaTwoPt hs y z) * ((1 + thermoEvolution hs)⁻¹ w r * (if r = x then 1 else 0)) -
      (2 * majoranaTwoPt hs x z) * ((1 + thermoEvolution hs)⁻¹ w r * (if r = y then 1 else 0)) +
      (2 * majoranaTwoPt hs x y) * ((1 + thermoEvolution hs)⁻¹ w r * (if r = z then 1 else 0)) :=
    fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hinv_pick]
  ring

end TwoPointAndWick

/-! ### Part 3: Block-Matrix Pfaffian API, Unconditional $Z_k^2 = \det(I + U_k)$, and Theorem 5.1 -/

section BlockPfaffianAndTheorem51

/-- Canonical indexing bijection `MajoranaIdx Γ ≃ Fin (4 * |Γ|)`. -/
noncomputable def majoranaEquiv (Γ : Type*) [Fintype Γ] :
    MajoranaIdx Γ ≃ Fin (4 * Fintype.card Γ) :=
  (majoranaIdxEquiv Γ).trans
    ((Equiv.prodCongr (Equiv.refl (Fin 4)) (Fintype.equivFin Γ)).trans finProdFinEquiv)

/-- Canonical doubled-block indexing bijection
`MajoranaIdx Γ ⊕ MajoranaIdx Γ ≃ Fin (2 * (4 * |Γ|))`. -/
noncomputable def blockIdxEquiv (Γ : Type*) [Fintype Γ] :
    MajoranaIdx Γ ⊕ MajoranaIdx Γ ≃ Fin (2 * (4 * Fintype.card Γ)) :=
  (Equiv.sumCongr (majoranaEquiv Γ) (majoranaEquiv Γ)).trans
    (finSumFinEquiv.trans (finCongr (two_mul (4 * Fintype.card Γ)).symm))

variable {Γ : Type*} [Fintype Γ]

/-- Reindexed $2(4|\Gamma|) \times 2(4|\Gamma|)$ block matrix
$\begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
noncomputable def blockMat (A B C D : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Matrix (Fin (2 * (4 * Fintype.card Γ))) (Fin (2 * (4 * Fintype.card Γ))) ℂ :=
  (Matrix.fromBlocks A B C D).reindex (blockIdxEquiv Γ) (blockIdxEquiv Γ)

/-- Block Pfaffian $\mathrm{Pf}\begin{pmatrix} A & -I \\ I & B \end{pmatrix}$ of two
$4|\Gamma| \times 4|\Gamma|$ matrices. -/
noncomputable def blockPfaffian [DecidableEq Γ]
    (A B : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : ℂ :=
  (blockMat A (-1) 1 B).pfaffian

private lemma blockMat_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    blockMat A₁ B₁ C₁ D₁ * blockMat A₂ B₂ C₂ D₂ =
      blockMat (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  rw [blockMat, blockMat, blockMat, ← Matrix.fromBlocks_multiply]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (blockIdxEquiv Γ).symm _ _ fun _ ↦ rfl

private lemma blockMat_transpose (A B C D : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    (blockMat A B C D)ᵀ = blockMat Aᵀ Cᵀ Bᵀ Dᵀ := by
  rw [blockMat, blockMat, ← Matrix.fromBlocks_transpose]; ext i j; rfl

private lemma blockMat_neg (A B C D : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    -blockMat A B C D = blockMat (-A) (-B) (-C) (-D) := by
  rw [blockMat, blockMat, ← Matrix.fromBlocks_neg]; ext i j; rfl

private lemma blockMat_det [DecidableEq Γ]
    (A B C D : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    (blockMat A B C D).det = (Matrix.fromBlocks A B C D).det :=
  Matrix.det_reindex_self _ _

private lemma blockMat_J [DecidableEq Γ] :
    blockMat (Γ := Γ) 0 (-1) 1 0 =
      (Matrix.J (Fin (4 * Fintype.card Γ)) ℂ).submatrix
        (finSumFinEquiv.trans (finCongr (two_mul (4 * Fintype.card Γ)).symm)).symm
        (finSumFinEquiv.trans (finCongr (two_mul (4 * Fintype.card Γ)).symm)).symm := by
  let e := finSumFinEquiv.trans (finCongr (two_mul (4 * Fintype.card Γ)).symm)
  ext i j
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  change Matrix.fromBlocks (0 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (-1) 1 0
      ((Equiv.sumCongr (majoranaEquiv Γ).symm (majoranaEquiv Γ).symm) (e.symm (e x)))
      ((Equiv.sumCongr (majoranaEquiv Γ).symm (majoranaEquiv Γ).symm) (e.symm (e y))) =
    Matrix.J (Fin (4 * Fintype.card Γ)) ℂ (e.symm (e x)) (e.symm (e y))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b <;> simp [Matrix.J, Matrix.one_apply]

private lemma pfaffian_blockMat_J [DecidableEq Γ] :
    (blockMat (Γ := Γ) 0 (-1) 1 0).pfaffian = 1 := by
  rw [blockMat_J, Matrix.pfaffian_J_reindex]
  have heven : Even (4 * Fintype.card Γ + (4 * Fintype.card Γ).choose 2) := by
    have hch : (4 * Fintype.card Γ).choose 2 = 2 * (Fintype.card Γ * (4 * Fintype.card Γ - 1)) := by
      rw [Nat.choose_two_right, show 4 * Fintype.card Γ * (4 * Fintype.card Γ - 1) =
        2 * (2 * (Fintype.card Γ * (4 * Fintype.card Γ - 1))) by ring,
        Nat.mul_div_right _ (by norm_num)]
    exact ⟨2 * Fintype.card Γ + Fintype.card Γ * (4 * Fintype.card Γ - 1), by rw [hch]; ring⟩
  exact Even.neg_one_pow heven

/-- Normalization of the block Pfaffian:
$\mathrm{Pf}\begin{pmatrix} A & -I \\ I & 0 \end{pmatrix} = 1$ for any skew-symmetric $A$. -/
theorem blockPfaffian_zero_right [DecidableEq Γ]
    {A : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hA : Aᵀ = -A) :
    blockPfaffian A 0 = 1 := by
  let L := blockMat (Γ := Γ) 1 0 (-(2⁻¹ : ℂ) • A) 1
  have hJ_tr : (blockMat (Γ := Γ) 0 (-1) 1 0)ᵀ = -blockMat 0 (-1) 1 0 := by
    rw [blockMat_transpose, blockMat_neg]; simp
  have hcong : Lᵀ * blockMat 0 (-1) 1 0 * L = blockMat A (-1) 1 0 := by
    have hLt : Lᵀ = blockMat 1 ((2⁻¹ : ℂ) • A) 0 1 := by simp [L, blockMat_transpose, hA]
    rw [hLt, blockMat_mul, blockMat_mul]
    congr 1 <;> ext x y <;> simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdetL : L.det = 1 := by
    rw [blockMat_det, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [blockPfaffian, ← hcong, Matrix.pfaffian_transpose_mul_mul hJ_tr (skew_diag_zero hJ_tr) L,
    hdetL, one_mul, pfaffian_blockMat_J]

/-- Determinant-square identity for the block Pfaffian:
$\left(\mathrm{Pf}\begin{pmatrix} A & -I \\ I & B \end{pmatrix}\right)^2 = \det(I + A B)$
for any skew-symmetric $A, B$. -/
theorem blockPfaffian_sq [DecidableEq Γ]
    {A B : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    blockPfaffian A B ^ 2 = (1 + A * B).det := by
  have htr : (blockMat A (-1) 1 B)ᵀ = -blockMat A (-1) 1 B := by
    rw [blockMat_transpose, blockMat_neg, hA, hB]; simp
  rw [blockPfaffian, Matrix.pfaffian_sq_eq_det htr (skew_diag_zero htr)]
  have hswap : blockMat (Γ := Γ) 0 1 (-1) 0 *
      (blockMat 1 (-A) 0 1 * blockMat A (-1) 1 B) = blockMat 1 B 0 (1 + A * B) := by
    rw [blockMat_mul, blockMat_mul]
    congr 1 <;> simp [add_comm]
  have hdet_swap : (blockMat (Γ := Γ) 0 1 (-1) 0).det = 1 := by
    rw [show blockMat (Γ := Γ) 0 1 (-1) 0 = -blockMat 0 (-1) 1 0 by rw [blockMat_neg]; simp,
      blockMat_J, show -((Matrix.J (Fin (4 * Fintype.card Γ)) ℂ).submatrix _ _) =
        Matrix.splitSymplectic ℂ (4 * Fintype.card Γ) by rw [Matrix.splitSymplectic_def]; rfl,
      Matrix.det_splitSymplectic]
  have hdet1 : (blockMat (Γ := Γ) 1 (-A) 0 1).det = 1 := by
    rw [blockMat_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdet2 : (blockMat (Γ := Γ) 1 B 0 (1 + A * B)).det = (1 + A * B).det := by
    rw [blockMat_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdet_eq := congrArg Matrix.det hswap
  rw [Matrix.det_mul, Matrix.det_mul, hdet_swap, hdet1, hdet2, one_mul, one_mul] at hdet_eq
  exact hdet_eq

/-- Matrix hyperbolic sine $\sinh(M) = \frac{1}{2}(e^M - e^{-M})$. -/
noncomputable def matSinh {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (2⁻¹ : ℂ) • (NormedSpace.exp M - NormedSpace.exp (-M))

/-- Matrix hyperbolic cosine $\cosh(M) = \frac{1}{2}(e^M + e^{-M})$. -/
noncomputable def matCosh {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (2⁻¹ : ℂ) • (NormedSpace.exp M + NormedSpace.exp (-M))

/-- Matrix hyperbolic tangent $\tanh(M) = (I - e^{-2M})(I + e^{-2M})^{-1}$. -/
noncomputable def matTanh {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (1 - NormedSpace.exp (-(2 : ℂ) • M)) * (1 + NormedSpace.exp (-(2 : ℂ) • M))⁻¹

theorem matSinh_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : Mᵀ = -M) : (matSinh M)ᵀ = -matSinh M := by
  simp only [matSinh, Matrix.transpose_smul, Matrix.transpose_sub, ← Matrix.exp_transpose,
    Matrix.transpose_neg, hM, neg_neg, ← smul_neg, neg_sub]

theorem matTanh_half_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) :
    matTanh ((2⁻¹ : ℂ) • h) = (1 - NormedSpace.exp (-h)) * (1 + NormedSpace.exp (-h))⁻¹ := by
  rw [matTanh, show -(2 : ℂ) • ((2⁻¹ : ℂ) • h) = -h by rw [neg_smul, smul_smul]; norm_num]

theorem matTanh_half_eq_two_inv_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (hdet : (1 + NormedSpace.exp (-h)).det ≠ 0) :
    matTanh ((2⁻¹ : ℂ) • h) = (2 : ℂ) • (1 + NormedSpace.exp (-h))⁻¹ - 1 := by
  rw [matTanh_half_eq, show (1 - NormedSpace.exp (-h)) =
      (2 : ℂ) • 1 - (1 + NormedSpace.exp (-h)) by ext i j; simp [two_smul],
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]

theorem matTanh_half_transpose [DecidableEq Γ]
    {h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hh : hᵀ = -h)
    (hdet : (1 + NormedSpace.exp (-h)).det ≠ 0) :
    (matTanh ((2⁻¹ : ℂ) • h))ᵀ = -matTanh ((2⁻¹ : ℂ) • h) := by
  rw [matTanh_half_eq_two_inv_sub_one hdet]
  exact cayley_skew_of_orth (exp_neg_mul_transpose_of_skew hh) hdet

private lemma det_one_add_two_sinh_quarter_sq [DecidableEq Γ]
    {h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hh : hᵀ = -h) :
    (1 + ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • h)) *
        ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • h))).det =
      (2⁻¹ : ℂ) ^ Fintype.card (MajoranaIdx Γ) * (1 + NormedSpace.exp (-h)).det := by
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hcoeff : ((Real.sqrt 2 : ℂ) * 2⁻¹) * ((Real.sqrt 2 : ℂ) * 2⁻¹) = 2⁻¹ := by
    calc ((Real.sqrt 2 : ℂ) * 2⁻¹) * ((Real.sqrt 2 : ℂ) * 2⁻¹)
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (2⁻¹ * 2⁻¹) := by ring
      _ = 2⁻¹ := by rw [hsq2]; norm_num
  have h1 : 1 + ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • h)) *
        ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • h)) =
      (2⁻¹ : ℂ) • (NormedSpace.exp ((2⁻¹ : ℂ) • h) * (1 + NormedSpace.exp (-h))) := by
    have hXp : NormedSpace.exp ((4⁻¹ : ℂ) • h) * NormedSpace.exp ((4⁻¹ : ℂ) • h) =
        NormedSpace.exp ((2⁻¹ : ℂ) • h) := by
      rw [exp_smul_mul_exp_smul]; congr 1; norm_num
    have hXm : NormedSpace.exp (-((4⁻¹ : ℂ) • h)) * NormedSpace.exp (-((4⁻¹ : ℂ) • h)) =
        NormedSpace.exp (-(2⁻¹ : ℂ) • h) := by
      rw [← neg_smul, exp_smul_mul_exp_smul]; congr 1; norm_num
    have hprod : NormedSpace.exp ((2⁻¹ : ℂ) • h) * NormedSpace.exp (-h) =
        NormedSpace.exp (-(2⁻¹ : ℂ) • h) := by
      rw [show -h = (-1 : ℂ) • h by simp, exp_smul_mul_exp_smul]; congr 1; norm_num
    rw [matSinh, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoeff,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hXp, hXm,
      exp_mul_exp_neg, exp_neg_mul_exp, Matrix.mul_add, Matrix.mul_one, hprod]
    generalize NormedSpace.exp ((2⁻¹ : ℂ) • h) = E1, NormedSpace.exp (-(2⁻¹ : ℂ) • h) = E2
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hh2 : ((2⁻¹ : ℂ) • h)ᵀ = -((2⁻¹ : ℂ) • h) := by rw [Matrix.transpose_smul, hh, smul_neg]
  rw [h1, Matrix.det_smul, Matrix.det_mul, det_exp_of_skew hh2, one_mul]

section UnconditionalDetIdentity

variable [LinearOrder Γ]

private lemma trace_neg_majoranaQuadRaw_mul
    {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)} (hskew : ∀ h' ∈ hs, h'ᵀ = -h')
    {h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hh : hᵀ = -h)
    (hdet : (1 + thermoEvolution hs).det ≠ 0) :
    Matrix.trace ((-majoranaQuadRaw h) * fockEvolution hs) =
      (4⁻¹ : ℂ) * Matrix.trace (((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1) * h) *
        fockPartition hs := by
  have hu : IsUnit (1 + thermoEvolution hs).det := isUnit_iff_ne_zero.mpr hdet
  have hraw : majoranaTwoPtRaw hs = (2 * fockPartition hs) • (1 + thermoEvolution hs)⁻¹ := by
    calc majoranaTwoPtRaw hs
        = (1 + thermoEvolution hs)⁻¹ * ((1 + thermoEvolution hs) * majoranaTwoPtRaw hs) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = (2 * fockPartition hs) • (1 + thermoEvolution hs)⁻¹ := by
          rw [one_add_thermoEvolution_mul_twoPtRaw hskew, Matrix.mul_smul, Matrix.mul_one]
  rw [majoranaQuadRaw_def, ← neg_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Finset.sum_mul, Matrix.trace_sum]
  have hterm : ∀ x : MajoranaIdx Γ,
      Matrix.trace ((∑ y : MajoranaIdx Γ, h x y • (majoranaOp x * majoranaOp y)) *
        fockEvolution hs) = ∑ y : MajoranaIdx Γ, h x y * majoranaTwoPtRaw hs x y := fun x ↦ by
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; rfl
  simp_rw [hterm, hraw, Matrix.smul_apply, smul_eq_mul]
  have htr : Matrix.trace (((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1) * h) =
      -∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ, h x y * (2 * (1 + thermoEvolution hs)⁻¹ x y) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_eq_zero_of_skew hh, sub_zero,
      Matrix.trace, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hyx : h y x = -h x y := by simpa using congr_fun (congr_fun hh x) y
    simp only [Matrix.smul_apply, smul_eq_mul, hyx]; ring
  rw [htr, show ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
        h x y * (2 * fockPartition hs * (1 + thermoEvolution hs)⁻¹ x y) =
      (∑ x, ∑ y, h x y * (2 * (1 + thermoEvolution hs)⁻¹ x y)) * fockPartition hs by
    simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma trace_inv_one_add_mul_cycle {A B h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ}
    (hh : hᵀ = -h) (hdetAB : (1 + A * B).det ≠ 0) (hdetBA : (1 + B * A).det ≠ 0) :
    Matrix.trace ((1 + A * B)⁻¹ * (A * (-h) * B)) =
      (2⁻¹ : ℂ) * Matrix.trace (((2 : ℂ) • (1 + B * A)⁻¹ - 1) * h) := by
  have huAB : IsUnit (1 + A * B).det := isUnit_iff_ne_zero.mpr hdetAB
  have huBA : IsUnit (1 + B * A).det := isUnit_iff_ne_zero.mpr hdetBA
  have hcyc : Matrix.trace ((1 + A * B)⁻¹ * (A * (-h) * B)) =
      Matrix.trace (B * (1 + A * B)⁻¹ * A * (-h)) := by
    rw [show (1 + A * B)⁻¹ * (A * (-h) * B) = ((1 + A * B)⁻¹ * A * (-h)) * B by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hcomm : B * (1 + A * B)⁻¹ = (1 + B * A)⁻¹ * B := by
    have h1 : B * (1 + A * B) = (1 + B * A) * B := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    calc B * (1 + A * B)⁻¹
        = (1 + B * A)⁻¹ * ((1 + B * A) * B) * (1 + A * B)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huBA, Matrix.one_mul]
      _ = (1 + B * A)⁻¹ * (B * (1 + A * B)) * (1 + A * B)⁻¹ := by rw [h1]
      _ = (1 + B * A)⁻¹ * B := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huAB, Matrix.mul_one]
  have hBA : B * (1 + A * B)⁻¹ * A = 1 - (1 + B * A)⁻¹ := by
    calc B * (1 + A * B)⁻¹ * A
        = (1 + B * A)⁻¹ * ((1 + B * A) - 1) := by rw [hcomm, Matrix.mul_assoc]; simp
      _ = 1 - (1 + B * A)⁻¹ := by rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ huBA, Matrix.mul_one]
  rw [hcyc, hBA, show (1 - (1 + B * A)⁻¹) * (-h) =
      (2⁻¹ : ℂ) • (((2 : ℂ) • (1 + B * A)⁻¹ - 1) * h) - (2⁻¹ : ℂ) • h by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, smul_sub, smul_smul]; ext x y; simp; ring,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_eq_zero_of_skew hh,
    smul_zero, sub_zero, smul_eq_mul]

/-- **Unconditional determinant-square identity** $Z_k^2 = \det(I + U_k)$ for every finite list of
skew-symmetric complex $4|\Gamma| \times 4|\Gamma|$ matrices `hs` (with zero non-vanishing
assumptions). -/
theorem fockPartition_sq_eq_det {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)}
    (hskew : ∀ h ∈ hs, hᵀ = -h) :
    fockPartition hs ^ 2 = (1 + thermoEvolution hs).det := by
  let F : ℂ → ℂ := fun z ↦ fockPartition (hs.map (z • ·))
  let D : ℂ → ℂ := fun z ↦ (1 + thermoEvolution (hs.map (z • ·))).det
  have hfock_sub : ∀ (z : ℂ) (l : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)),
      ((l.map fun h ↦ -majoranaQuadRaw h).map fun A ↦ NormedSpace.exp (z • A)).prod =
        fockEvolution (l.map (z • ·)) := fun z l ↦ by
    simp only [fockEvolution, List.map_map]
    congr 1; exact List.map_congr_left fun h _ ↦ by
      simp [Function.comp_apply, majoranaQuadRaw_smul, smul_neg]
  have hthermo_sub : ∀ (z : ℂ) (l : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)),
      ((l.map Neg.neg).map fun A ↦ NormedSpace.exp (z • A)).prod =
        thermoEvolution (l.map (z • ·)) := fun z l ↦ by
    simp only [thermoEvolution, List.map_map]
    congr 1; exact List.map_congr_left fun h _ ↦ by simp [Function.comp_apply, smul_neg]
  have hF_eq : ∀ z : ℂ, F z =
      Matrix.trace (((hs.map fun h ↦ -majoranaQuadRaw h).map
        fun A ↦ NormedSpace.exp (z • A)).prod) := fun z ↦ by rw [hfock_sub]; rfl
  have hD_eq : ∀ z : ℂ, D z =
      (1 + ((hs.map Neg.neg).map fun A ↦ NormedSpace.exp (z • A)).prod).det := fun z ↦ by
    rw [hthermo_sub]
  have hF_diff : Differentiable ℂ F := by
    rw [show F = _ from funext hF_eq]
    exact differentiable_trace_entrywise fun i j z ↦
      (hasDerivAt_list_exp_prod_entry _ z i j).differentiableAt
  have hD_diff : Differentiable ℂ D := by
    rw [show D = _ from funext hD_eq]
    exact differentiable_det_entrywise fun i j z ↦
      ((hasDerivAt_const z ((1 : Matrix _ _ ℂ) i j)).add
        (hasDerivAt_list_exp_prod_entry _ z i j)).differentiableAt
  have hF0 : F 0 = (4 : ℂ) ^ Fintype.card Γ := by
    rw [hF_eq 0, show (hs.map fun h ↦ -majoranaQuadRaw h).map
      (fun A ↦ NormedSpace.exp ((0 : ℂ) • A)) = List.replicate hs.length 1 by
      simp only [zero_smul, NormedSpace.exp_zero, List.map_const', List.length_map],
      List.prod_replicate, one_pow, fock_trace_one]
  have hD0 : D 0 = (2 : ℂ) ^ Fintype.card (MajoranaIdx Γ) := by
    rw [hD_eq 0, show (hs.map Neg.neg).map (fun A ↦ NormedSpace.exp ((0 : ℂ) • A)) =
        List.replicate hs.length 1 by
      simp only [zero_smul, NormedSpace.exp_zero, List.map_const', List.length_map],
      List.prod_replicate, one_pow, ← two_smul ℂ (1 : Matrix _ _ ℂ), Matrix.det_smul,
      Matrix.det_one, mul_one]
  have hD0_ne : D 0 ≠ 0 := by rw [hD0]; exact pow_ne_zero _ two_ne_zero
  have hF0_sq : F 0 ^ 2 = D 0 := by
    have hcard : Fintype.card (MajoranaIdx Γ) = 4 * Fintype.card Γ := by
      simpa using Fintype.card_congr (majoranaEquiv Γ)
    rw [hF0, hD0, hcard, ← pow_mul, pow_mul 2 4, mul_comm (Fintype.card Γ) 2, pow_mul]; norm_num
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (hD_diff.continuous.continuousAt.eventually_ne hD0_ne)
  have hD_ne_ball : ∀ z ∈ Metric.ball (0 : ℂ) δ, D z ≠ 0 := fun z hz ↦
    hball (by simpa [Metric.mem_ball] using hz)
  have hskew_z : ∀ (z : ℂ), ∀ h' ∈ hs.map (z • ·), h'ᵀ = -h' := fun z h' hh' ↦ by
    rcases List.mem_map.mp hh' with ⟨h, hh, rfl⟩
    rw [Matrix.transpose_smul, hskew h hh, smul_neg]
  have hquot_deriv : ∀ z ∈ Metric.ball (0 : ℂ) δ, HasDerivAt (fun w ↦ F w ^ 2 / D w) 0 z := by
    intro z hz
    have hDz : D z ≠ 0 := hD_ne_ball z hz
    let hsZ := hs.map (z • ·)
    let U := thermoEvolution hsZ
    have hrot_det : ∀ k : Fin hs.length,
        (1 + thermoEvolution (hsZ.drop k ++ hsZ.take k)).det = D z := fun k ↦ by
      have hU_split : U = thermoEvolution (hsZ.take k) * thermoEvolution (hsZ.drop k) := by
        rw [← thermoEvolution_append, List.take_append_drop]
      have hskew_tk : ∀ h' ∈ hsZ.take k, h'ᵀ = -h' := fun h' hh' ↦
        hskew_z z h' (List.mem_of_mem_take hh')
      have htk := thermoEvolution_transpose_mul hskew_tk
      have hdet_tk := det_thermoEvolution hskew_tk
      have hconj : (thermoEvolution (hsZ.take k))ᵀ * (1 + U) * thermoEvolution (hsZ.take k) =
          1 + thermoEvolution (hsZ.drop k ++ hsZ.take k) := by
        rw [hU_split, thermoEvolution_append, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
          htk, ← Matrix.mul_assoc (thermoEvolution (hsZ.take k))ᵀ, htk, Matrix.one_mul]
      rw [← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_tk, one_mul, mul_one]
    let lam : ℂ := ∑ k : Fin hs.length, (2⁻¹ : ℂ) *
      Matrix.trace (((2 : ℂ) • (1 + thermoEvolution (hsZ.drop k ++ hsZ.take k))⁻¹ - 1) * hs[k])
    have hF_d : HasDerivAt F ((2⁻¹ : ℂ) * lam * F z) z := by
      have hd_raw : HasDerivAt F
          (Matrix.trace (∑ k : Fin (hs.map fun h ↦ -majoranaQuadRaw h).length,
            (((hs.map fun h ↦ -majoranaQuadRaw h).take k).map
              fun A ↦ NormedSpace.exp (z • A)).prod *
            (hs.map fun h ↦ -majoranaQuadRaw h)[k] *
            (((hs.map fun h ↦ -majoranaQuadRaw h).drop k).map
              fun A ↦ NormedSpace.exp (z • A)).prod)) z := by
        rw [show F = _ from funext hF_eq]
        exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_list_exp_prod_entry _ z i i
      refine hd_raw.congr_deriv ?_
      rw [Matrix.trace_sum]
      let e : Fin hs.length ≃ Fin (hs.map fun h ↦ -majoranaQuadRaw h).length :=
        finCongr (List.length_map _).symm
      rw [← Equiv.sum_comp e]
      simp only [lam, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have htake : (((hs.map fun h ↦ -majoranaQuadRaw h).take (e k)).map
            fun A ↦ NormedSpace.exp (z • A)).prod = fockEvolution (hsZ.take k) := by
        simpa [e, hsZ, ← List.map_take] using hfock_sub z (hs.take k)
      have hdrop : (((hs.map fun h ↦ -majoranaQuadRaw h).drop (e k)).map
            fun A ↦ NormedSpace.exp (z • A)).prod = fockEvolution (hsZ.drop k) := by
        simpa [e, hsZ, ← List.map_drop] using hfock_sub z (hs.drop k)
      have hcyc : Matrix.trace (fockEvolution (hsZ.take k) * (-majoranaQuadRaw hs[k]) *
            fockEvolution (hsZ.drop k)) =
          Matrix.trace ((-majoranaQuadRaw hs[k]) * fockEvolution (hsZ.drop k ++ hsZ.take k)) := by
        rw [fockEvolution_append, Matrix.mul_assoc,
          Matrix.trace_mul_comm (fockEvolution (hsZ.take k)), Matrix.mul_assoc]
      have hpart_rot : fockPartition (hsZ.drop k ++ hsZ.take k) = F z := by
        simp only [fockPartition, fockEvolution_append, F]
        rw [Matrix.trace_mul_comm, ← fockEvolution_append, List.take_append_drop]
      have hskew_rot : ∀ h' ∈ hsZ.drop k ++ hsZ.take k, h'ᵀ = -h' := fun h' hh' ↦
        (List.mem_append.mp hh').elim (fun h1 ↦ hskew_z z h' (List.mem_of_mem_drop h1))
          (fun h2 ↦ hskew_z z h' (List.mem_of_mem_take h2))
      rw [htake, hdrop, show (hs.map fun h ↦ -majoranaQuadRaw h)[e k] = -majoranaQuadRaw hs[k] by
        simp [e], hcyc, trace_neg_majoranaQuadRaw_mul hskew_rot (hskew hs[k] (List.getElem_mem _))
        (by rw [hrot_det k]; exact hDz), hpart_rot]
      ring
    have hD_d : HasDerivAt D (lam * D z) z := by
      have hU_eq : ((hs.map Neg.neg).map fun A ↦ NormedSpace.exp (z • A)).prod = U :=
        hthermo_sub z hs
      have hd_raw : HasDerivAt D
          (D z * Matrix.trace ((1 + U)⁻¹ *
            ∑ k : Fin (hs.map Neg.neg).length,
              (((hs.map Neg.neg).take k).map fun A ↦ NormedSpace.exp (z • A)).prod *
              (hs.map Neg.neg)[k] *
              (((hs.map Neg.neg).drop k).map fun A ↦ NormedSpace.exp (z • A)).prod)) z := by
        rw [show D = _ from funext hD_eq]
        have h := hasDerivAt_det_of_ne_zero
          (A := fun w ↦ 1 + ((hs.map Neg.neg).map fun A ↦ NormedSpace.exp (w • A)).prod)
          (fun i j ↦ (hasDerivAt_list_exp_prod_entry (hs.map Neg.neg) z i j).const_add _)
          (by rw [hU_eq]; exact hDz)
        exact h.congr_deriv (by dsimp only; rw [hU_eq])
      refine hd_raw.congr_deriv ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, mul_comm (D z), Finset.sum_mul]
      let e : Fin hs.length ≃ Fin (hs.map Neg.neg).length := finCongr (List.length_map _).symm
      rw [← Equiv.sum_comp e]
      simp only [lam, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have htake : (((hs.map Neg.neg).take (e k)).map fun A ↦ NormedSpace.exp (z • A)).prod =
          thermoEvolution (hsZ.take k) := by
        simpa [e, hsZ, ← List.map_take] using hthermo_sub z (hs.take k)
      have hdrop : (((hs.map Neg.neg).drop (e k)).map fun A ↦ NormedSpace.exp (z • A)).prod =
          thermoEvolution (hsZ.drop k) := by
        simpa [e, hsZ, ← List.map_drop] using hthermo_sub z (hs.drop k)
      have hU_split : U = thermoEvolution (hsZ.take k) * thermoEvolution (hsZ.drop k) := by
        rw [← thermoEvolution_append, List.take_append_drop]
      have hdetBA : (1 + thermoEvolution (hsZ.drop k) * thermoEvolution (hsZ.take k)).det ≠ 0 := by
        rw [← thermoEvolution_append, hrot_det k]; exact hDz
      rw [htake, hdrop, show (hs.map Neg.neg)[e k] = -hs[k] by simp [e], hU_split,
        trace_inv_one_add_mul_cycle (hskew hs[k] (List.getElem_mem _))
          (by rw [← hU_split]; exact hDz) hdetBA, ← thermoEvolution_append]
    have hFsq_d : HasDerivAt (fun w ↦ F w ^ 2) (lam * F z ^ 2) z :=
      (hF_d.pow 2).congr_deriv (by norm_num; ring)
    exact (hFsq_d.div hD_d hDz).congr_deriv (by field_simp [hDz]; ring)
  have hconst_ball : ∀ z ∈ Metric.ball (0 : ℂ) δ, F z ^ 2 / D z = F 0 ^ 2 / D 0 := fun z hz ↦
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) δ).isPreconnected
      (fun w hw ↦ (hquot_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hquot_deriv w hw).deriv) hz (Metric.mem_ball_self hδ_pos)
  have hev : (fun z ↦ F z ^ 2) =ᶠ[𝓝 (0 : ℂ)] D := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with z hz
    have hq := hconst_ball z hz
    rw [hF0_sq, div_self hD0_ne] at hq
    exact (div_eq_one_iff_eq (hD_ne_ball z hz)).mp hq
  have hall := AnalyticOnNhd.eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hF_diff.pow 2))
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hD_diff) hev
  simpa [F, D] using congr_fun hall 1

/-- Equivalence $Z_k \ne 0 \iff \det(I + U_k) \ne 0$. -/
theorem fockPartition_ne_zero_iff_det_ne_zero
    {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)} (hskew : ∀ h ∈ hs, hᵀ = -h) :
    fockPartition hs ≠ 0 ↔ (1 + thermoEvolution hs).det ≠ 0 := by
  rw [← fockPartition_sq_eq_det hskew, ne_eq, ne_eq, sq_eq_zero_iff]

/-- Han–Wan–Yao Pfaffian recursion:
$$Z_k = Z_{k-1} \cdot \mathrm{Pf}\begin{pmatrix} G_{k-1} & -I \\ I & \tanh(h_k/2) \end{pmatrix}
\cdot \mathrm{Pf}\begin{pmatrix} \sqrt{2}\sinh(h_k/4) & -I \\
I & \sqrt{2}\sinh(h_k/4) \end{pmatrix}$$
whenever $\det(I + U_{k-1}) \ne 0$ and $\det(I + e^{-h_k}) \ne 0$. -/
theorem theorem_5_1_pfaffian_recursion
    {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)} (hskew : ∀ h' ∈ hs, h'ᵀ = -h')
    {h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hh : hᵀ = -h)
    (hU : (1 + thermoEvolution hs).det ≠ 0)
    (hh_det : (1 + NormedSpace.exp (-h)).det ≠ 0) :
    fockPartition (hs ++ [h]) =
      fockPartition hs *
        blockPfaffian (majoranaCorrMat hs) (matTanh ((2⁻¹ : ℂ) • h)) *
        blockPfaffian ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • h))
          ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • h)) := by
  let U := thermoEvolution hs
  let Z := fockPartition hs
  let G := majoranaCorrMat hs
  have hZ_ne : Z ≠ 0 := (fockPartition_ne_zero_iff_det_ne_zero hskew).mpr hU
  have hG_eq : G = (1 - U) * (1 + U)⁻¹ := (theorem_5_1_corrMat hskew hZ_ne hU).2
  have hG_skew : Gᵀ = -G := majoranaCorrMat_transpose hskew hZ_ne hU
  let Pmat : ℂ → Matrix (Fin (2 * (4 * Fintype.card Γ))) (Fin (2 * (4 * Fintype.card Γ))) ℂ :=
    fun z ↦ blockMat G (-(1 + NormedSpace.exp (-(z • h))))
      (1 + NormedSpace.exp (z • h)) (NormedSpace.exp (z • h) - NormedSpace.exp (-(z • h)))
  let Qval : ℂ → ℂ := fun z ↦
    blockPfaffian ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • (z • h)))
      ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • (z • h)))
  let L : ℂ → ℂ := fun z ↦ (1 + NormedSpace.exp (-(z • h))).det * fockPartition (hs ++ [z • h])
  let R : ℂ → ℂ := fun z ↦ Z * (Pmat z).pfaffian * Qval z
  have hP_cong : ∀ z : ℂ, (1 + NormedSpace.exp (-(z • h))).det ≠ 0 →
      (Pmat z).pfaffian =
        (1 + NormedSpace.exp (-(z • h))).det * blockPfaffian G (matTanh ((2⁻¹ : ℂ) • (z • h))) := by
    intro z hEz
    set E := NormedSpace.exp (-(z • h))
    have hzh : (z • h)ᵀ = -(z • h) := by rw [Matrix.transpose_smul, hh, smul_neg]
    have hEt : Eᵀ = NormedSpace.exp (z • h) := by
      rw [← Matrix.exp_transpose, Matrix.transpose_neg, hzh, neg_neg]
    have huE : IsUnit (1 + E).det := isUnit_iff_ne_zero.mpr hEz
    let C := blockMat (Γ := Γ) 1 0 0 (1 + E)
    have hCt : Cᵀ = blockMat 1 0 0 (1 + NormedSpace.exp (z • h)) := by
      simp only [C, blockMat_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.transpose_add, hEt]
    have hmid_tr : (blockMat G (-1) 1 (matTanh ((2⁻¹ : ℂ) • (z • h))))ᵀ =
        -blockMat G (-1) 1 (matTanh ((2⁻¹ : ℂ) • (z • h))) := by
      rw [blockMat_transpose, blockMat_neg, hG_skew, matTanh_half_transpose hzh hEz]; simp
    have hCmul : Cᵀ * blockMat G (-1) 1 (matTanh ((2⁻¹ : ℂ) • (z • h))) * C = Pmat z := by
      rw [hCt, blockMat_mul, blockMat_mul]
      simp only [Pmat, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        neg_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
      congr 1
      rw [matTanh_half_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huE,
        Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        exp_mul_exp_neg]
      abel
    have hdetC : C.det = (1 + E).det := by
      rw [blockMat_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    rw [← hCmul, Matrix.pfaffian_transpose_mul_mul hmid_tr (skew_diag_zero hmid_tr) C, hdetC,
      blockPfaffian]
  have hsq_eq : ∀ z : ℂ, (1 + NormedSpace.exp (-(z • h))).det ≠ 0 → L z ^ 2 = R z ^ 2 := by
    intro z hEz
    set E := NormedSpace.exp (-(z • h))
    have hzh : (z • h)ᵀ = -(z • h) := by rw [Matrix.transpose_smul, hh, smul_neg]
    have hskew' : ∀ h' ∈ hs ++ [z • h], h'ᵀ = -h' := fun h' hh' ↦
      (List.mem_append.mp hh').elim (hskew h')
        (fun h2 ↦ by rw [List.mem_singleton.mp h2]; exact hzh)
    have hLsq : L z ^ 2 = (1 + E).det ^ 2 * (1 + U * E).det := by
      simp only [L, mul_pow, fockPartition_sq_eq_det hskew', thermoEvolution_append, U, E]
      simp [thermoEvolution]
    have huU : IsUnit (1 + U).det := isUnit_iff_ne_zero.mpr hU
    have huE : IsUnit (1 + E).det := isUnit_iff_ne_zero.mpr hEz
    have hGg : 1 + G * matTanh ((2⁻¹ : ℂ) • (z • h)) =
        (2 : ℂ) • ((1 + U)⁻¹ * (1 + U * E) * (1 + E)⁻¹) := by
      have hcommU : (1 - U) * (1 + U)⁻¹ = (1 + U)⁻¹ * (1 - U) := by
        have h1 : (1 + U) * (1 - U) = (1 - U) * (1 + U) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
            Matrix.mul_one]; abel
        calc (1 - U) * (1 + U)⁻¹
            = (1 + U)⁻¹ * ((1 - U) * (1 + U)) * (1 + U)⁻¹ := by
              rw [← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huU, Matrix.one_mul]
          _ = (1 + U)⁻¹ * (1 - U) := by
              simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huU, Matrix.mul_one]
      rw [hG_eq, hcommU, matTanh_half_eq]
      calc 1 + (1 + U)⁻¹ * (1 - U) * ((1 - E) * (1 + E)⁻¹)
          = (1 + U)⁻¹ * ((1 + U) * (1 + E)) * (1 + E)⁻¹ +
              (1 + U)⁻¹ * ((1 - U) * (1 - E)) * (1 + E)⁻¹ := by
            rw [← Matrix.mul_assoc (1 + U)⁻¹, Matrix.nonsing_inv_mul _ huU, Matrix.one_mul,
              Matrix.mul_nonsing_inv _ huE]; simp only [Matrix.mul_assoc]
        _ = (1 + U)⁻¹ * ((1 + U) * (1 + E) + (1 - U) * (1 - E)) * (1 + E)⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul]
        _ = (2 : ℂ) • ((1 + U)⁻¹ * (1 + U * E) * (1 + E)⁻¹) := by
            rw [show (1 + U) * (1 + E) + (1 - U) * (1 - E) = (2 : ℂ) • (1 + U * E) by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
                Matrix.one_mul, Matrix.mul_one]; ext i j; simp; ring,
              Matrix.mul_smul, Matrix.smul_mul]
    have hPf1_sq : blockPfaffian G (matTanh ((2⁻¹ : ℂ) • (z • h))) ^ 2 =
        (2 : ℂ) ^ Fintype.card (MajoranaIdx Γ) * (1 + U).det⁻¹ * (1 + U * E).det *
          (1 + E).det⁻¹ := by
      rw [blockPfaffian_sq hG_skew (matTanh_half_transpose hzh hEz), hGg, Matrix.det_smul,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']; ring
    have hsinh_skew : ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • (z • h)))ᵀ =
        -((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • (z • h))) := by
      rw [Matrix.transpose_smul, matSinh_transpose (by rw [Matrix.transpose_smul, hzh, smul_neg]),
        smul_neg]
    have hPf2_sq : Qval z ^ 2 = (2⁻¹ : ℂ) ^ Fintype.card (MajoranaIdx Γ) * (1 + E).det := by
      rw [blockPfaffian_sq hsinh_skew hsinh_skew, det_one_add_two_sinh_quarter_sq hzh]
    have hpow2 : (2 : ℂ) ^ Fintype.card (MajoranaIdx Γ) *
        (2⁻¹ : ℂ) ^ Fintype.card (MajoranaIdx Γ) = 1 := by rw [← mul_pow]; norm_num
    have hZsq : Z ^ 2 = (1 + U).det := fockPartition_sq_eq_det hskew
    have hP' : (Pmat z).pfaffian =
        (1 + E).det * blockPfaffian G (matTanh ((2⁻¹ : ℂ) • (z • h))) := hP_cong z hEz
    rw [hLsq]; simp only [R, mul_pow, hP', hPf1_sq, hPf2_sq, hZsq]
    have h1 : (1 + U).det * (1 + U).det⁻¹ = 1 := mul_inv_cancel₀ hU
    have h2 : (1 + E).det⁻¹ * (1 + E).det = 1 := inv_mul_cancel₀ hEz
    calc (1 + E).det ^ 2 * (1 + U * E).det
        = ((1 + U).det * (1 + U).det⁻¹) *
            ((2 : ℂ) ^ Fintype.card (MajoranaIdx Γ) * (2⁻¹ : ℂ) ^ Fintype.card (MajoranaIdx Γ)) *
            ((1 + E).det⁻¹ * (1 + E).det) * ((1 + E).det ^ 2 * (1 + U * E).det) := by
          rw [h1, hpow2, h2]; ring
      _ = _ := by ring
  have hE0_ne : (1 + NormedSpace.exp (-((0 : ℂ) • h))).det ≠ 0 := by
    rw [zero_smul, neg_zero, NormedSpace.exp_zero, ← two_smul ℂ (1 : Matrix _ _ ℂ),
      Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ two_ne_zero
  have hL0 : L 0 = (2 : ℂ) ^ Fintype.card (MajoranaIdx Γ) * Z := by
    have hpart0 : fockPartition (hs ++ [0]) = Z := by
      simp [fockPartition, fockEvolution, majoranaQuadRaw_zero, NormedSpace.exp_zero, Z]
    simp only [L, zero_smul, hpart0, neg_zero, NormedSpace.exp_zero,
      ← two_smul ℂ (1 : Matrix _ _ ℂ), Matrix.det_smul, Matrix.det_one, mul_one]
  have hR0 : R 0 = (2 : ℂ) ^ Fintype.card (MajoranaIdx Γ) * Z := by
    have hP0 := hP_cong 0 hE0_ne
    have hT0 : matTanh ((2⁻¹ : ℂ) • ((0 : ℂ) • h)) = 0 := by simp [matTanh, NormedSpace.exp_zero]
    have hQ0 : Qval 0 = 1 := by
      simp only [Qval, zero_smul, smul_zero, matSinh, neg_zero, NormedSpace.exp_zero, sub_self]
      exact blockPfaffian_zero_right (by simp)
    rw [hT0, blockPfaffian_zero_right hG_skew, mul_one, zero_smul, neg_zero, NormedSpace.exp_zero,
      ← two_smul ℂ (1 : Matrix _ _ ℂ), Matrix.det_smul, Matrix.det_one, mul_one] at hP0
    simp only [R, hP0, hQ0, mul_one]; ring
  have hexp_diff : ∀ (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (i j : MajoranaIdx Γ),
      Differentiable ℂ (fun z : ℂ ↦ NormedSpace.exp (z • M) i j) := fun M i j z ↦
    (hasDerivAt_exp_smul_entry M z i j).differentiableAt
  have hdet_diff : Differentiable ℂ (fun z : ℂ ↦ (1 + NormedSpace.exp (-(z • h))).det) :=
    differentiable_det_entrywise fun i j ↦ by
      have hfn : (fun z : ℂ ↦ (1 + NormedSpace.exp (-(z • h))) i j) =
          fun z ↦ (1 : Matrix _ _ ℂ) i j + NormedSpace.exp (z • (-h)) i j :=
        funext fun z ↦ by simp [smul_neg]
      rw [hfn]; exact (differentiable_const _).fun_add (hexp_diff (-h) i j)
  have hL_diff : Differentiable ℂ L := by
    refine hdet_diff.mul ?_
    have hfn : (fun z : ℂ ↦ fockPartition (hs ++ [z • h])) =
        fun z ↦ Matrix.trace (fockEvolution hs * NormedSpace.exp (z • (-majoranaQuadRaw h))) :=
      funext fun z ↦ by simp [fockPartition, fockEvolution, majoranaQuadRaw_smul, smul_neg]
    rw [hfn]
    exact differentiable_trace_entrywise
      (differentiable_matrix_mul_entry (fun _ _ ↦ differentiable_const _)
        (fun i j z ↦ (hasDerivAt_exp_smul_entry (-majoranaQuadRaw h) z i j).differentiableAt))
  have hR_diff : Differentiable ℂ R := by
    have hP_diff : Differentiable ℂ (fun z ↦ (Pmat z).pfaffian) :=
      differentiable_pfaffian_entrywise fun i j ↦ by
        simp only [Pmat, blockMat, Matrix.reindex_apply, Matrix.submatrix_apply]
        rcases (blockIdxEquiv Γ).symm i with a | a <;> rcases (blockIdxEquiv Γ).symm j with b | b
        · exact differentiable_const _
        · simp only [Matrix.fromBlocks_apply₁₂]
          rw [show (fun z : ℂ ↦ (-(1 + NormedSpace.exp (-(z • h)))) a b) =
            fun z ↦ -((1 : Matrix _ _ ℂ) a b + NormedSpace.exp (z • (-h)) a b) from
              funext fun z ↦ by simp [smul_neg]]
          exact ((differentiable_const ((1 : Matrix _ _ ℂ) a b)).fun_add
            (hexp_diff (-h) a b)).fun_neg
        · simp only [Matrix.fromBlocks_apply₂₁]
          exact (differentiable_const ((1 : Matrix _ _ ℂ) a b)).fun_add (hexp_diff h a b)
        · simp only [Matrix.fromBlocks_apply₂₂]
          rw [show (fun z : ℂ ↦ (NormedSpace.exp (z • h) - NormedSpace.exp (-(z • h))) a b) =
            fun z ↦ NormedSpace.exp (z • h) a b - NormedSpace.exp (z • (-h)) a b from
              funext fun z ↦ by simp [smul_neg]]
          exact (hexp_diff h a b).fun_sub (hexp_diff (-h) a b)
    have hQ_diff : Differentiable ℂ Qval := by
      have hS_diff (a b : MajoranaIdx Γ) : Differentiable ℂ
          (fun z : ℂ ↦ ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • (z • h))) a b) := by
        rw [show (fun z : ℂ ↦ ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • (z • h))) a b) =
            fun z ↦ ((Real.sqrt 2 : ℂ) * 2⁻¹) * (NormedSpace.exp (z • ((4⁻¹ : ℂ) • h)) a b -
              NormedSpace.exp (z • (-(4⁻¹ : ℂ) • h)) a b) from funext fun z ↦ by
          simp only [matSinh, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          rw [show (4⁻¹ : ℂ) • (z • h) = z • ((4⁻¹ : ℂ) • h) by rw [smul_comm],
            show -(z • ((4⁻¹ : ℂ) • h)) = z • (-(4⁻¹ : ℂ) • h) by rw [← smul_neg, ← neg_smul]]
          ring]
        exact ((hexp_diff ((4⁻¹ : ℂ) • h) a b).fun_sub
          (hexp_diff (-(4⁻¹ : ℂ) • h) a b)).const_mul _
      refine differentiable_pfaffian_entrywise fun i j ↦ ?_
      simp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases (blockIdxEquiv Γ).symm i with a | a <;> rcases (blockIdxEquiv Γ).symm j with b | b
      · exact hS_diff a b
      · exact differentiable_const _
      · exact differentiable_const _
      · exact hS_diff a b
    exact (hP_diff.const_mul Z).mul hQ_diff
  have hsum0_ne : L 0 + R 0 ≠ 0 := by
    rw [hL0, hR0, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hZ_ne)
  have hev : L =ᶠ[𝓝 (0 : ℂ)] R := by
    filter_upwards [hdet_diff.continuous.continuousAt.eventually_ne hE0_ne,
      (hL_diff.continuous.add hR_diff.continuous).continuousAt.eventually_ne hsum0_ne] with z hEz hS
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hsq_eq z hEz :
      (L z - R z) * (L z + R z) = 0)).resolve_right hS)
  have h1 := congr_fun (AnalyticOnNhd.eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hL_diff)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hR_diff) hev) 1
  simp only [L, R, one_smul] at h1
  rw [hP_cong 1 (by simpa using hh_det)] at h1; simp only [one_smul] at h1
  simpa [Z, G, Qval] using mul_left_cancel₀ hh_det (by linear_combination h1 :
    (1 + NormedSpace.exp (-h)).det * fockPartition (hs ++ [h]) =
      (1 + NormedSpace.exp (-h)).det * (Z * blockPfaffian G (matTanh ((2⁻¹ : ℂ) • h)) * Qval 1))
end UnconditionalDetIdentity
end BlockPfaffianAndTheorem51

end Papers.arxiv_2511_13581
