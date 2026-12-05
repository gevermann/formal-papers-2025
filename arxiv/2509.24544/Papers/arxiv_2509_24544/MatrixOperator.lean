module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Eigenvalue Bounds, Auxiliary Operator $I_t$, and PSD Square-Root Perturbation

This module formalizes the spectral and matrix-analytic foundations of Mosig, Agazzi, and
Trevisan, *"Quantitative convergence of trained single layer neural networks to Gaussian
processes"* (`arXiv:2509.24544v1`):

1. **Extremal eigenvalues of real symmetric matrices (`symmLamMin`, `symmLamMax`) and Weyl
   perturbation (Assumption 2, Remark B.17)**: totalized-safe smallest and largest eigenvalues of
   symmetric `n × n` real matrices, two-sided Rayleigh quotient sandwiches, positive-definiteness
   and Gram norm bounds, and Frobenius-norm Weyl eigenvalue perturbation estimates.
2. **Scalar and matrix operator $I_t$ (Definition 2.2) and Lemma A.1**: continuous functional
calculus definition `matrixIt t B`,
   spectral decomposition, algebraic identities `I_t(B) B = B I_t(B) = 1 - exp(-t B)`, invertible
   closed form, entrywise and Euclidean integral representations, sequential continuity on real
   symmetric matrices, time differentiation, Euclidean norm and Duhamel perturbation bounds, and
   a spectral Jensen lower bound on `‖exp(-t B) z‖`.
3. **Positive-semidefinite square root (`psdSqrt`) and subspace Sylvester perturbation**:
   functional-calculus square root of PSD matrices and Frobenius perturbation bound under kernel
   inclusion `ker B ⊆ ker A`.
-/

public section

namespace Papers.arxiv_2509_24544

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Extremal Eigenvalues of Real Symmetric Matrices -/

/-- Smallest eigenvalue $\lambda_{\min}(B)$ of a real symmetric matrix
$B \in \mathbb{R}^{n \times n}$ for $n \ge 1$ (returning $0$ when $n = 0$ or $B$ is not
symmetric). -/
noncomputable def symmLamMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  @dite ℝ (B.IsHermitian ∧ 0 < n) (Classical.propDecidable _)
    (fun h ↦ h.1.eigenvalues₀
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simpa using h.2) zero_lt_one⟩)
    (fun _ ↦ 0)

/-- Largest eigenvalue $\lambda_{\max}(B)$ of a real symmetric matrix
$B \in \mathbb{R}^{n \times n}$ for $n \ge 1$ (returning $0$ when $n = 0$ or $B$ is not
symmetric). -/
noncomputable def symmLamMax {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  @dite ℝ (B.IsHermitian ∧ 0 < n) (Classical.propDecidable _)
    (fun h ↦ h.1.eigenvalues₀ ⟨0, by simpa using h.2⟩)
    (fun _ ↦ 0)

/-- Unfolding `symmLamMin` on a nonempty real symmetric matrix. -/
theorem symmLamMin_of_isSymm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hn : 1 ≤ n) :
    symmLamMin B = (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simp; omega) zero_lt_one⟩ :=
  dite_eq_left_of_eq_true (eq_true ⟨Matrix.isHermitian_iff_isSymm.mpr hB, by omega⟩)

/-- Unfolding `symmLamMax` on a nonempty real symmetric matrix. -/
theorem symmLamMax_of_isSymm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hn : 1 ≤ n) :
    symmLamMax B = (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀ ⟨0, by simp; omega⟩ :=
  dite_eq_left_of_eq_true (eq_true ⟨Matrix.isHermitian_iff_isSymm.mpr hB, by omega⟩)

private lemma symmLamMin_le_eigenvalue {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (i : Fin n) :
    symmLamMin B ≤ (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues i := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  rw [symmLamMin_of_isSymm hB hn]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [← e.apply_symm_apply i, hH.eigenvalues_apply_equivOfCardEq]
  exact hH.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := (e.symm i).isLt; omega)

/-- For any real symmetric matrix $B$, $\lambda_{\min}(B) \le \lambda_{\max}(B)$. -/
theorem symmLamMin_le_symmLamMax {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    symmLamMin B ≤ symmLamMax B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [symmLamMin, symmLamMax]
  · rw [symmLamMin_of_isSymm hB hn, symmLamMax_of_isSymm hB hn]
    exact (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀_antitone
      (Fin.le_def.mpr (Nat.zero_le _))

/-- Lower Rayleigh quotient bound: $\lambda_{\min}(B) \|v\|^2 \le \langle v, B v \rangle$. -/
theorem symmLamMin_mul_norm_sq_le_inner {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (v : EuclideanSpace ℝ (Fin n)) :
    symmLamMin B * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin B v⟫_ℝ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let hH := Matrix.isHermitian_iff_isSymm.mpr hB
    rw [symmLamMin_of_isSymm hB hn]
    exact hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v

/-- Upper Rayleigh quotient bound: $\langle v, B v \rangle \le \lambda_{\max}(B) \|v\|^2$. -/
theorem inner_le_symmLamMax_mul_norm_sq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, Matrix.toEuclideanLin B v⟫_ℝ ≤ symmLamMax B * ‖v‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let hH := Matrix.isHermitian_iff_isSymm.mpr hB
    rw [symmLamMax_of_isSymm hB hn]
    exact hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v

/-- PSD matrices have nonnegative `symmLamMin` in all dimensions $n \in \mathbb{N}$. -/
theorem posSemidef_imp_symmLamMin_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) : 0 ≤ symmLamMin B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [symmLamMin]
  · rw [symmLamMin_of_isSymm hB.isHermitian.isSymm hn]; exact hB.eigenvalues₀_nonneg _

/-- For $n \ge 1$ and symmetric $B$, $B$ is positive definite iff $0 < \lambda_{\min}(B)$. -/
theorem posDef_iff_symmLamMin_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hn : 1 ≤ n) : B.PosDef ↔ 0 < symmLamMin B := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  rw [symmLamMin_of_isSymm hB hn]
  refine ⟨fun hpd ↦ ?_, hH.posDef_of_eigenvalues₀_last_pos⟩
  rw [← hH.eigenvalues_apply_equivOfCardEq]; exact (hH.posDef_iff_eigenvalues_pos.mp hpd) _

/-- Euclidean operator upper bound for PSD matrices: $\|B v\| \le \lambda_{\max}(B) \|v\|$. -/
theorem norm_toEuclideanLin_mul_le_symmLamMax {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin B v‖ ≤ symmLamMax B * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [symmLamMax_of_isSymm hB.isHermitian.isSymm hn]
    exact hB.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm v

/-- Gram lower norm bound: $\sqrt{\lambda_{\min}(J^\top J)} \|v\| \le \|J v\|$. -/
theorem sqrt_symmLamMin_mul_norm_le {κ : Type*} [Fintype κ] {n : ℕ}
    (J : Matrix κ (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (symmLamMin (Jᵀ * J)) * ‖v‖ ≤ ‖Matrix.toEuclideanLin J v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hpsd : (Jᵀ * J).PosSemidef := Matrix.posSemidef_transpose_mul_self J
    rw [symmLamMin_of_isSymm hpsd.isHermitian.isSymm hn]
    exact Matrix.sqrt_eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin hpsd v

section WeylPerturbation

open scoped Matrix.Norms.Frobenius

/-- Weyl Frobenius perturbation bound for $\lambda_{\min}$ on symmetric matrices:
$|\lambda_{\min}(A) - \lambda_{\min}(B)| \le \|A - B\|_F$. -/
theorem abs_symmLamMin_sub_le_frobenius {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : |symmLamMin A - symmLamMin B| ≤ ‖A - B‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [symmLamMin, norm_nonneg]
  · rw [symmLamMin_of_isSymm hA hn, symmLamMin_of_isSymm hB hn]
    exact ((Matrix.isHermitian_iff_isSymm.mpr hA).abs_eigenvalues₀_sub_le_norm
      (Matrix.isHermitian_iff_isSymm.mpr hB) _).trans (Matrix.l2_opNorm_le_frobeniusNorm (A - B))

/-- Weyl Frobenius perturbation bound for $\lambda_{\max}$ on symmetric matrices:
$|\lambda_{\max}(A) - \lambda_{\max}(B)| \le \|A - B\|_F$. -/
theorem abs_symmLamMax_sub_le_frobenius {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : |symmLamMax A - symmLamMax B| ≤ ‖A - B‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [symmLamMax, norm_nonneg]
  · rw [symmLamMax_of_isSymm hA hn, symmLamMax_of_isSymm hB hn]
    exact ((Matrix.isHermitian_iff_isSymm.mpr hA).abs_eigenvalues₀_sub_le_norm
      (Matrix.isHermitian_iff_isSymm.mpr hB) _).trans (Matrix.l2_opNorm_le_frobeniusNorm (A - B))

/-- Spectral lower bound: if symmetric $A, B$ satisfy $\|A - B\|_F \le \lambda_{\min}(B) / 2$, then
$\lambda_{\min}(B) / 2 \le \lambda_{\min}(A)$. -/
theorem symmLamMin_div_two_le_of_frobenius_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : ‖A - B‖ ≤ symmLamMin B / 2) :
    symmLamMin B / 2 ≤ symmLamMin A := by
  linarith [(abs_le.mp (abs_symmLamMin_sub_le_frobenius hA hB)).1]

/-- Spectral upper bound: if symmetric $A, B$ satisfy $\|A - B\|_F \le \lambda_{\min}(B) / 2$, then
$\lambda_{\max}(A) \le \lambda_{\max}(B) + \lambda_{\min}(B) / 2$. -/
theorem symmLamMax_le_of_frobenius_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : ‖A - B‖ ≤ symmLamMin B / 2) :
    symmLamMax A ≤ symmLamMax B + symmLamMin B / 2 := by
  linarith [(abs_le.mp (abs_symmLamMax_sub_le_frobenius hA hB)).2]

end WeylPerturbation

/-! ### 2. Scalar and Matrix Operator $I_t$ (Definition 2.2) and Lemma A.1 -/

/-- Scalar functional-calculus kernel $I_t(a) = (1 - e^{-a t}) / a$ ($a \neq 0$), $I_t(0) = t$. -/
noncomputable def scalarIt (t a : ℝ) : ℝ :=
  if a = 0 then t else (1 - Real.exp (-a * t)) / a

@[simp] theorem scalarIt_zero_right (t : ℝ) : scalarIt t 0 = t := by simp [scalarIt]

@[simp] theorem scalarIt_zero_left (a : ℝ) : scalarIt 0 a = 0 := by simp [scalarIt]

theorem scalarIt_of_ne_zero (t : ℝ) {a : ℝ} (ha : a ≠ 0) :
    scalarIt t a = (1 - Real.exp (-a * t)) / a := by simp [scalarIt, ha]

theorem scalarIt_mul (t a : ℝ) : scalarIt t a * a = 1 - Real.exp (-a * t) := by
  by_cases ha : a = 0 <;> simp [scalarIt_of_ne_zero, ha]

theorem mul_scalarIt (t a : ℝ) : a * scalarIt t a = 1 - Real.exp (-a * t) := by
  rw [mul_comm, scalarIt_mul]

/-- Time derivative $\frac{d}{dt} I_t(a) = e^{-a t}$. -/
theorem hasDerivAt_scalarIt (a t : ℝ) :
    HasDerivAt (fun s ↦ scalarIt s a) (Real.exp (-a * t)) t := by
  by_cases ha : a = 0
  · subst ha; simpa [scalarIt] using hasDerivAt_id' t
  · have hlin : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
      simpa using (hasDerivAt_id' t).const_mul (-a)
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-a * s)) (a * Real.exp (-a * t)) t := by
      simpa [neg_mul, mul_comm] using (hasDerivAt_const t (1 : ℝ)).fun_sub hlin.exp
    have hdiv := hsub.div_const a
    rw [mul_div_cancel_left₀ _ ha] at hdiv
    simpa [scalarIt_of_ne_zero _ ha] using hdiv

/-- Integral representation $I_t(a) = \int_0^t e^{-a s}\,ds$. -/
theorem scalarIt_eq_integral (t a : ℝ) :
    scalarIt t a = ∫ s in (0 : ℝ)..t, Real.exp (-a * s) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_scalarIt a s)
    (Continuous.intervalIntegrable (by fun_prop) 0 t), scalarIt_zero_left, sub_zero]

/-- Continuity of $a \mapsto I_t(a)$ on $\mathbb{R}$ for every fixed $t \in \mathbb{R}$. -/
theorem continuous_scalarIt (t : ℝ) : Continuous (scalarIt t) := by
  rw [funext (scalarIt_eq_integral t)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a s : ℝ ↦ Real.exp (-a * s)) (by fun_prop) 0 t

theorem scalarIt_nonneg {t : ℝ} (ht : 0 ≤ t) (a : ℝ) : 0 ≤ scalarIt t a := by
  rw [scalarIt_eq_integral]
  exact intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le

theorem scalarIt_le_time {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) : scalarIt t a ≤ t := by
  rw [scalarIt_eq_integral]
  exact (intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) 0 t)
    intervalIntegrable_const fun s hs ↦
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hs.1)).trans_eq
    (by simp)

theorem scalarIt_le_inv (t : ℝ) {a : ℝ} (ha : 0 < a) : scalarIt t a ≤ a⁻¹ := by
  rw [scalarIt_of_ne_zero t ha.ne', ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * t)]) ha.le

/-- Exact antiderivative $\int_0^t I_s(a) e^{-a s}\,ds = I_t(a)^2 / 2$. -/
theorem integral_scalarIt_mul_exp (t a : ℝ) :
    (∫ s in (0 : ℝ)..t, scalarIt s a * Real.exp (-a * s)) = scalarIt t a ^ 2 / 2 := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ scalarIt u a ^ 2 / 2) (scalarIt s a * Real.exp (-a * s)) s := by
    intro s _; convert ((hasDerivAt_scalarIt a s).pow 2).div_const 2 using 1; ring
  have hc : Continuous (fun s ↦ scalarIt s a) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_scalarIt a s).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc.mul (by fun_prop)).intervalIntegrable 0 t), scalarIt_zero_left]
  ring

/-- Coarse upper bound $\int_0^t I_s(a)\,ds \le t^2 / 2$ for $t \ge 0$ and $a \ge 0$. -/
theorem integral_scalarIt_le_half_time_sq {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    (∫ s in (0 : ℝ)..t, scalarIt s a) ≤ t ^ 2 / 2 := by
  have hc : Continuous (fun s ↦ scalarIt s a) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_scalarIt a s).continuousAt
  exact (intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
    (continuous_id.intervalIntegrable 0 t) fun s hs ↦ scalarIt_le_time hs.1 ha).trans_eq (by simp)

/-- Matrix functional-calculus operator $I_t(B) = \mathrm{cfc}(I_t, B)$. -/
noncomputable def matrixIt {n : ℕ} (t : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  cfc (scalarIt t) B

private lemma spectral_theorem_real {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hH : B.IsHermitian) :
    B = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]; rfl

private lemma cfc_eq_spectral_real {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hH : B.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f B = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i ↦ f (hH.eigenvalues i)) *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]; rfl

/-- Spectral decomposition of $I_t(B)$ for real symmetric matrices $B$. -/
theorem matrixIt_eq_spectral {n : ℕ} (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    matrixIt t B =
      ((Matrix.isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal
          (fun i ↦ scalarIt t ((Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues i)) *
        ((Matrix.isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
  cfc_eq_spectral_real (Matrix.isHermitian_iff_isSymm.mpr hB) (scalarIt t)

private lemma unitary_mul_transpose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 ∧
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  ⟨by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U,
    by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U⟩

private lemma exp_neg_smul_eq_spectral {n : ℕ} (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hH : B.IsHermitian) :
    NormedSpace.exp ((-t) • B) =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ Real.exp (-hH.eigenvalues i * t)) *
        (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  set U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUUt, hUtU⟩ := unitary_mul_transpose hH.eigenvectorUnitary
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUUt, hUtU⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hUUt
  have hsmul : (-t) • B = U * Matrix.diagonal (fun i ↦ -hH.eigenvalues i * t) * U⁻¹ := by
    calc (-t) • B = (-t) • (U * Matrix.diagonal hH.eigenvalues * Uᵀ) :=
          congrArg ((-t) • ·) (spectral_theorem_real hH)
      _ = U * Matrix.diagonal (fun i ↦ -hH.eigenvalues i * t) * U⁻¹ := by
          rw [hU_inv]
          ext i j
          simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
            Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsmul, Matrix.exp_conj _ _ hU_unit, hU_inv, Matrix.exp_diagonal]
  congr 3; funext i; simp [Real.exp_eq_exp_ℝ]

/-- Symmetry of $I_t(B)$ for symmetric $B$. -/
theorem isSymm_matrixIt {n : ℕ} (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (matrixIt t B).IsSymm := by
  rw [Matrix.IsSymm, matrixIt_eq_spectral t hB]; simp [Matrix.mul_assoc]

/-- Right functional-calculus identity $I_t(B) B = 1 - \exp(-t B)$ for symmetric $B$. -/
theorem matrixIt_mul_self {n : ℕ} (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    matrixIt t B * B = 1 - NormedSpace.exp ((-t) • B) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  set U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUUt, hUtU⟩ := unitary_mul_transpose hH.eigenvectorUnitary
  rw [exp_neg_smul_eq_spectral t hH]
  calc matrixIt t B * B
      = (U * Matrix.diagonal (fun i ↦ scalarIt t (hH.eigenvalues i)) * Uᵀ) *
          (U * Matrix.diagonal hH.eigenvalues * Uᵀ) :=
        congrArg₂ (· * ·) (matrixIt_eq_spectral t hB) (spectral_theorem_real hH)
    _ = U * (Matrix.diagonal (fun i ↦ scalarIt t (hH.eigenvalues i)) *
          (Uᵀ * U) * Matrix.diagonal hH.eigenvalues) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ 1 - Real.exp (-hH.eigenvalues i * t)) * Uᵀ := by
        rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 3; funext i; exact scalarIt_mul t _
    _ = 1 - U * Matrix.diagonal (fun i ↦ Real.exp (-hH.eigenvalues i * t)) * Uᵀ := by
        have hd : Matrix.diagonal (fun i ↦ 1 - Real.exp (-hH.eigenvalues i * t)) =
            1 - Matrix.diagonal (fun i ↦ Real.exp (-hH.eigenvalues i * t)) := by
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
        rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUt]

/-- Left functional-calculus identity $B I_t(B) = 1 - \exp(-t B)$ for symmetric $B$. -/
theorem self_mul_matrixIt {n : ℕ} (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    B * matrixIt t B = 1 - NormedSpace.exp ((-t) • B) := by
  calc B * matrixIt t B = (matrixIt t B * B)ᵀ := by
        rw [Matrix.transpose_mul, hB.eq, (isSymm_matrixIt t hB).eq]
    _ = (1 - NormedSpace.exp ((-t) • B))ᵀ := by rw [matrixIt_mul_self t hB]
    _ = 1 - NormedSpace.exp ((-t) • B) := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, ← Matrix.exp_transpose,
          Matrix.transpose_smul, hB.eq]

/-- Invertible closed form: when symmetric $B$ is invertible,
$I_t(B) = (1 - \exp(-t B)) B^{-1}$. -/
theorem matrixIt_eq_sub_exp_mul_inv {n : ℕ} (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hU : IsUnit B) :
    matrixIt t B = (1 - NormedSpace.exp ((-t) • B)) * B⁻¹ := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hU
  rw [← matrixIt_mul_self t hB, Matrix.mul_assoc, Matrix.mul_nonsing_inv B hdet, Matrix.mul_one]

private lemma toEuclideanCLM_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) := by
  let φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  have hM : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • M ^ k)
      (φ.symm (NormedSpace.exp (φ M))) := by
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (φ M)).map
      φ.symm.toAlgEquiv.toAlgHom.toAddMonoidHom Matrix.continuous_toEuclideanCLM_symm).congr_fun
      fun k ↦ ?_
    dsimp [Function.comp_def]
    rw [map_smul, map_pow, StarAlgEquiv.symm_apply_apply]
  have hexp : NormedSpace.exp M = φ.symm (NormedSpace.exp (φ M)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]; exact hM.tsum_eq
  rw [hexp, StarAlgEquiv.apply_symm_apply]

private lemma continuous_matrix_exp {n : ℕ} :
    Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  let E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  have hexpE : Continuous (NormedSpace.exp : E → E) := by
    rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : E),
      ← NormedSpace.expSeries_radius_eq_top ℝ E]
    exact NormedSpace.continuousOn_exp (𝕂 := ℝ)
  have heq : (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun M ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
        (NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M)) := by
    ext M i j; rw [← toEuclideanCLM_exp, StarAlgEquiv.symm_apply_apply]
  rw [heq]
  exact Matrix.continuous_toEuclideanCLM_symm.comp (hexpE.comp Matrix.continuous_toEuclideanCLM)

/-- Time derivative $\frac{d}{dt}(I_t(B) v) = \exp(-t B) v$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasDerivAt_matrixIt_toEuclideanLin {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanLin (matrixIt s B) v)
      (Matrix.toEuclideanLin (NormedSpace.exp ((-t) • B)) v) t := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  set U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let L : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun d ↦ Matrix.toEuclideanLin (U * Matrix.diagonal d * Uᵀ) v
      map_add' := fun d₁ d₂ ↦ by
        have hd : Matrix.diagonal (d₁ + d₂) = Matrix.diagonal d₁ + Matrix.diagonal d₂ := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
        rw [hd, Matrix.mul_add, Matrix.add_mul, map_add, LinearMap.add_apply]
      map_smul' := fun r d ↦ by
        have hd : Matrix.diagonal (r • d) = r • Matrix.diagonal d := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, map_smul,
          LinearMap.smul_apply, RingHom.id_apply] }
  have hd : HasDerivAt (fun s : ℝ ↦ fun i : Fin n ↦ scalarIt s (hH.eigenvalues i))
      (fun i : Fin n ↦ Real.exp (-hH.eigenvalues i * t)) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_scalarIt (hH.eigenvalues i) t
  have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have hfun :
      (L.toContinuousLinearMap ∘ fun s : ℝ ↦ fun i : Fin n ↦ scalarIt s (hH.eigenvalues i)) =
      fun s ↦ Matrix.toEuclideanLin (matrixIt s B) v := by
    funext s
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, L]
    rw [matrixIt_eq_spectral s hB]
  have hval : L.toContinuousLinearMap (fun i ↦ Real.exp (-hH.eigenvalues i * t)) =
      Matrix.toEuclideanLin (NormedSpace.exp ((-t) • B)) v := by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, L]
    rw [exp_neg_smul_eq_spectral t hH]
  rwa [hfun, hval] at hcomp

/-- Coordinatewise Euclidean integral representation of `matrixIt t B`. -/
theorem matrixIt_toEuclideanLin_apply_eq_integral {n : ℕ} (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanLin (matrixIt t B) v) i =
      ∫ s in (0 : ℝ)..t, (Matrix.toEuclideanLin (NormedSpace.exp ((-s) • B)) v) i := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i ∘L
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ (Matrix.toEuclideanLin (matrixIt u B) v) i)
      ((Matrix.toEuclideanLin (NormedSpace.exp ((-s) • B)) v) i) s :=
    fun s ↦ proj.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_matrixIt_toEuclideanLin hB v s)
  have hcont : Continuous
      (fun s : ℝ ↦ (Matrix.toEuclideanLin (NormedSpace.exp ((-s) • B)) v) i) := by
    have hc : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • B)) :=
      continuous_matrix_exp.comp (continuous_id.neg.smul continuous_const)
    exact proj.continuous.comp ((ContinuousLinearMap.apply ℝ _ v).continuous.comp
      (Matrix.continuous_toEuclideanCLM.comp hc))
  have h0 : matrixIt 0 B = 0 := by rw [matrixIt_eq_spectral 0 hB]; simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable 0 t), h0]; simp

/-- Entrywise integral representation: $(I_t(B))_{i j} = \int_0^t (\exp(-s B))_{i j}\,ds$. -/
theorem matrixIt_apply_eq_integral {n : ℕ} (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (i j : Fin n) :
    matrixIt t B i j = ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • B)) i j := by
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single] using
    matrixIt_toEuclideanLin_apply_eq_integral t hB (EuclideanSpace.single j 1) i

/-- Sequential continuity of `matrixIt t`: if symmetric matrices $B_k$ converge to a symmetric
matrix $B$, then $I_t(B_k) \to I_t(B)$. -/
theorem tendsto_matrixIt {n : ℕ} (t : ℝ) {Bseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hseq : ∀ k, (Bseq k).IsSymm) (hB : B.IsSymm)
    (htend : Tendsto Bseq atTop (𝓝 B)) :
    Tendsto (fun k ↦ matrixIt t (Bseq k)) atTop (𝓝 (matrixIt t B)) := by
  let F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun M ↦ Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • M)) i j
  have hF_cont : Continuous F := continuous_matrix fun i j ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (M : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) ↦ (NormedSpace.exp ((-s) • M)) i j)
      ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_matrix_exp.comp (continuous_snd.neg.smul continuous_fst)))) 0 t
  have hF_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → F M = matrixIt t M := fun M hM ↦ by
    ext i j; exact (matrixIt_apply_eq_integral t hM i j).symm
  rw [← hF_eq B hB]
  exact ((hF_cont.tendsto B).comp htend).congr fun k ↦ hF_eq (Bseq k) (hseq k)

private lemma norm_orth_toEuclideanLin {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ * W = 1)
    (x : EuclideanSpace ℝ (Fin n)) : ‖W.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖W.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x := x)]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hW] using
      Matrix.inner_toEuclideanLin_toEuclideanLin W 1 x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_spectral_toEuclideanLin_le {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) {d : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, |d i| ≤ C) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (U * Matrix.diagonal d * Uᵀ) v‖ ≤ C * ‖v‖ := by
  have hcomp : Matrix.toEuclideanLin (U * Matrix.diagonal d * Uᵀ) v =
      U.toEuclideanLin ((Matrix.diagonal d).toEuclideanLin ((Uᵀ).toEuclideanLin v)) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp, norm_orth_toEuclideanLin hUtU]
  set w := (Uᵀ).toEuclideanLin v
  rw [← norm_orth_toEuclideanLin (W := Uᵀ) (by simpa using hUUt) v]
  have hsq : ‖(Matrix.diagonal d).toEuclideanLin w‖ ^ 2 ≤ (C * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ((Matrix.diagonal d).toEuclideanLin w) i = d i * w i := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using Matrix.mulVec_diagonal d w.ofLp i
    rw [hcoord, norm_mul, mul_pow, Real.norm_eq_abs (d i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg _)) hsq

/-- Exponential decay bound: $\|\exp(-t B) v\| \le e^{-\lambda_{\min}(B) t} \|v\|$ for symmetric
$B$ and $t \ge 0$. -/
theorem norm_exp_neg_smul_toEuclideanLin_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (NormedSpace.exp ((-t) • B)) v‖ ≤
      Real.exp (-symmLamMin B * t) * ‖v‖ := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  obtain ⟨hUUt, hUtU⟩ := unitary_mul_transpose hH.eigenvectorUnitary
  rw [exp_neg_smul_eq_spectral t hH]
  refine norm_spectral_toEuclideanLin_le _ hUtU hUUt (Real.exp_pos _).le (fun i ↦ ?_) v
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right (neg_le_neg (symmLamMin_le_eigenvalue hB i)) ht

/-- Contraction bound $\|\exp(-t B) v\| \le \|v\|$ for PSD $B$ and $t \ge 0$ in all dimensions. -/
theorem norm_exp_neg_smul_toEuclideanLin_le_self {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (NormedSpace.exp ((-t) • B)) v‖ ≤ ‖v‖ := by
  refine (norm_exp_neg_smul_toEuclideanLin_le hB.isHermitian.isSymm ht v).trans ?_
  have hexp : Real.exp (-symmLamMin B * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (posSemidef_imp_symmLamMin_nonneg hB)) ht)
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg v)).trans_eq (one_mul _)

/-- Linear-in-time bound $\|I_t(B) v\| \le t \|v\|$ for PSD $B$ and $t \ge 0$. -/
theorem norm_matrixIt_toEuclideanLin_le_time {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (matrixIt t B) v‖ ≤ t * ‖v‖ := by
  obtain ⟨hUUt, hUtU⟩ := unitary_mul_transpose hB.isHermitian.eigenvectorUnitary
  rw [matrixIt, cfc_eq_spectral_real hB.isHermitian (scalarIt t)]
  refine norm_spectral_toEuclideanLin_le _ hUtU hUUt ht (fun i ↦ ?_) v
  rw [abs_of_nonneg (scalarIt_nonneg ht _)]
  exact scalarIt_le_time ht (hB.eigenvalues_nonneg i)

/-- Time-uniform bound $\|I_t(B) v\| \le \lambda_{\min}(B)^{-1} \|v\|$ for positive-definite $B$
with $n \ge 1$ and $t \ge 0$. -/
theorem norm_matrixIt_toEuclideanLin_le_inv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (matrixIt t B) v‖ ≤ (symmLamMin B)⁻¹ * ‖v‖ := by
  have hsymm : B.IsSymm := hB.isHermitian.isSymm
  have hpos : 0 < symmLamMin B := (posDef_iff_symmLamMin_pos hsymm hn).mp hB
  obtain ⟨hUUt, hUtU⟩ := unitary_mul_transpose hB.isHermitian.eigenvectorUnitary
  rw [matrixIt, cfc_eq_spectral_real hB.isHermitian (scalarIt t)]
  refine norm_spectral_toEuclideanLin_le _ hUtU hUUt (inv_nonneg.mpr hpos.le) (fun i ↦ ?_) v
  have hli : symmLamMin B ≤ hB.isHermitian.eigenvalues i := symmLamMin_le_eigenvalue hsymm i
  rw [abs_of_nonneg (scalarIt_nonneg ht _)]
  exact (scalarIt_le_inv t (hpos.trans_le hli)).trans (inv_anti₀ hpos hli)

section DuhamelPerturbation

open scoped Matrix.Norms.Frobenius

private lemma norm_toEuclideanLin_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin M w‖ ≤ ‖M‖ * ‖w‖ := by
  have hop : ‖Matrix.toEuclideanLin M w‖ ≤
      @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M * ‖w‖ := by
    open scoped Matrix.Norms.L2Operator in exact M.l2_opNorm_mulVec w
  exact hop.trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_frobeniusNorm M) (norm_nonneg w))

private lemma norm_exp_sub_exp_toEuclideanLin_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {μ : ℝ} (hμA : μ ≤ symmLamMin A) (hμB : μ ≤ symmLamMin B)
    {s : ℝ} (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) - NormedSpace.exp ((-s) • B)) v‖ ≤
      s * Real.exp (-μ * s) * ‖A - B‖ * ‖v‖ := by
  let φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let LA := φ A; let LB := φ B
  let G : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun τ ↦ NormedSpace.exp (τ • (-LA)) * NormedSpace.exp ((τ - s) • LB)
  let G' : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun τ ↦ -(NormedSpace.exp (τ • (-LA)) * (LA - LB) * NormedSpace.exp ((τ - s) • LB))
  have ha : ∀ τ : ℝ, NormedSpace.exp (τ • (-LA)) = φ (NormedSpace.exp ((-τ) • A)) := fun τ ↦ by
    rw [toEuclideanCLM_exp, neg_smul, smul_neg, map_neg, map_smul]
  have hb : ∀ τ : ℝ, NormedSpace.exp ((τ - s) • LB) = φ (NormedSpace.exp ((-(s - τ)) • B)) :=
    fun τ ↦ by rw [toEuclideanCLM_exp, neg_sub, map_smul]
  have hG : ∀ τ : ℝ, HasDerivAt (fun u ↦ G u v) (G' τ v) τ := by
    intro τ
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-LA) τ
    have hsub_t : HasDerivAt (fun u : ℝ ↦ u - s) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const s
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - s) • LB))
        (LB * NormedSpace.exp ((τ - s) • LB)) τ := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) LB (τ - s)).scomp τ hsub_t
    refine ((ContinuousLinearMap.apply ℝ _ v).hasFDerivAt.comp_hasDerivAt τ
      (h1.mul h2)).congr_deriv ?_
    have hop : NormedSpace.exp (τ • -LA) * -LA * NormedSpace.exp ((τ - s) • LB) +
        NormedSpace.exp (τ • -LA) * (LB * NormedSpace.exp ((τ - s) • LB)) = G' τ := by
      dsimp only [G']
      rw [mul_neg, neg_mul, mul_sub, sub_mul, mul_assoc, neg_sub, ← mul_assoc _ LB _]
      abel
    exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ T v) hop
  have hG_mat : ∀ τ : ℝ, G τ v = Matrix.toEuclideanLin
      (NormedSpace.exp ((-τ) • A) * NormedSpace.exp ((-(s - τ)) • B)) v := fun τ ↦ by
    change (NormedSpace.exp (τ • (-LA)) * NormedSpace.exp ((τ - s) • LB)) v = _
    rw [ha τ, hb τ, ← map_mul, Matrix.toEuclideanCLM_apply]
  have hbound : ∀ τ ∈ Ico 0 s, ‖G' τ v‖ ≤ Real.exp (-μ * s) * ‖A - B‖ * ‖v‖ := by
    intro τ hτ
    have hsτ : 0 ≤ s - τ := sub_nonneg.mpr hτ.2.le
    set w := Matrix.toEuclideanLin (NormedSpace.exp ((-(s - τ)) • B)) v
    have hw : ‖w‖ ≤ Real.exp (-μ * (s - τ)) * ‖v‖ :=
      (norm_exp_neg_smul_toEuclideanLin_le hB hsτ v).trans <| mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hμB) hsτ)) (norm_nonneg v)
    have hg'v : G' τ v =
        -Matrix.toEuclideanLin (NormedSpace.exp ((-τ) • A)) (Matrix.toEuclideanLin (A - B) w) := by
      change -((NormedSpace.exp (τ • (-LA)) * (LA - LB) * NormedSpace.exp ((τ - s) • LB)) v) = _
      have hsub : LA - LB = φ (A - B) := (map_sub φ A B).symm
      rw [ha τ, hb τ, hsub, ← map_mul, ← map_mul]
      simp only [φ, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, w]
    rw [hg'v, norm_neg]
    calc ‖Matrix.toEuclideanLin (NormedSpace.exp ((-τ) • A)) (Matrix.toEuclideanLin (A - B) w)‖
        ≤ Real.exp (-symmLamMin A * τ) * ‖Matrix.toEuclideanLin (A - B) w‖ :=
          norm_exp_neg_smul_toEuclideanLin_le hA hτ.1 _
      _ ≤ Real.exp (-μ * τ) * (‖A - B‖ * (Real.exp (-μ * (s - τ)) * ‖v‖)) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hμA) hτ.1))
            ((norm_toEuclideanLin_le_frobenius (A - B) w).trans
              (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp (-μ * τ) * Real.exp (-μ * (s - τ))) * ‖A - B‖ * ‖v‖ := by ring
      _ = Real.exp (-μ * s) * ‖A - B‖ * ‖v‖ := by rw [← Real.exp_add]; congr 3; ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun τ _ ↦ (hG τ).hasDerivWithinAt) hbound s (right_mem_Icc.mpr hs)
  have hgs : G s v - G 0 v =
      Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) - NormedSpace.exp ((-s) • B)) v := by
    simp [hG_mat, map_sub]
  rw [← hgs]; exact hmvt.trans_eq (by ring)

/-- **Duhamel perturbation bound for $I_t$**: if symmetric $A, B \in \mathbb{R}^{n \times n}$
have $\lambda_{\min}(A) \ge \mu > 0$ and $\lambda_{\min}(B) \ge \mu > 0$, then for all $t \ge 0$,
$\|(I_t(A) - I_t(B)) v\| \le (\|A - B\|_F / \mu^2) \|v\|$. -/
theorem norm_matrixIt_sub_toEuclideanLin_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {μ : ℝ} (hμ : 0 < μ)
    (hμA : μ ≤ symmLamMin A) (hμB : μ ≤ symmLamMin B)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (matrixIt t A - matrixIt t B) v‖ ≤ (‖A - B‖ / μ ^ 2) * ‖v‖ := by
  let f : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanLin (matrixIt s A - matrixIt s B) v
  let f' : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) - NormedSpace.exp ((-s) • B)) v
  have hf : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    simpa only [f, f', map_sub, LinearMap.sub_apply] using
      (hasDerivAt_matrixIt_toEuclideanLin hA v s).fun_sub
        (hasDerivAt_matrixIt_toEuclideanLin hB v s)
  let Φ : ℝ → ℝ := fun s ↦ ((1 - (1 + μ * s) * Real.exp (-μ * s)) / μ ^ 2) * (‖A - B‖ * ‖v‖)
  let Φ' : ℝ → ℝ := fun s ↦ s * Real.exp (-μ * s) * ‖A - B‖ * ‖v‖
  have hΦ : ∀ s : ℝ, HasDerivAt Φ (Φ' s) s := by
    intro s
    have hlin1 : HasDerivAt (fun u : ℝ ↦ 1 + μ * u) μ s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_id' s).const_mul μ)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-μ * u)) (Real.exp (-μ * s) * (-μ)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (-μ)).exp
    refine ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hlin1.mul hexp)).div_const
      (μ ^ 2)).mul_const (‖A - B‖ * ‖v‖)).congr_deriv ?_
    have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ.ne'
    dsimp only [Φ']; field_simp [hμ2]; ring
  have hf0 : ‖f 0‖ ≤ Φ 0 := by
    have hIt0 : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → matrixIt 0 M = 0 := fun M hM ↦ by
      rw [matrixIt_eq_spectral 0 hM]; simp
    simp [f, Φ, hIt0 A hA, hIt0 B hB]
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ ↦ (hf s).continuousAt.continuousWithinAt) (fun s _ ↦ (hf s).hasDerivWithinAt) hf0 hΦ
    (fun s hs ↦ norm_exp_sub_exp_toEuclideanLin_le hA hB hμA hμB hs.1 v) (right_mem_Icc.mpr ht)
  have hfrac : (1 - (1 + μ * t) * Real.exp (-μ * t)) / μ ^ 2 ≤ 1 / μ ^ 2 :=
    div_le_div_of_nonneg_right
      (by linarith [mul_nonneg (by positivity : 0 ≤ 1 + μ * t) (Real.exp_pos (-μ * t)).le])
      (sq_nonneg μ)
  exact hle.trans <| (mul_le_mul_of_nonneg_right hfrac
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

end DuhamelPerturbation

/-- **Spectral Jensen lower bound on the matrix exponential**: for any symmetric $B$ and nonzero
$z \in \mathbb{R}^n$, $\|z\| \exp(-t \langle z, B z \rangle / \|z\|^2) \le \|\exp(-t B) z\|$. -/
theorem norm_exp_neg_smul_toEuclideanLin_ge {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (t : ℝ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ‖z‖ * Real.exp (-t * (⟪z, Matrix.toEuclideanLin B z⟫_ℝ / ‖z‖ ^ 2)) ≤
      ‖Matrix.toEuclideanLin (NormedSpace.exp ((-t) • B)) z‖ := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  set U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUUt, _⟩ := unitary_mul_transpose hH.eigenvectorUnitary
  set c : EuclideanSpace ℝ (Fin n) := (Uᵀ).toEuclideanLin z
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
  have hc_sq : ∑ i : Fin n, (c i) ^ 2 = ‖z‖ ^ 2 := by
    rw [← norm_orth_toEuclideanLin (W := Uᵀ) (by simpa using hUUt) z, EuclideanSpace.norm_sq_eq]
    simp [c, Real.norm_eq_abs, sq_abs]
  have hquad_diag : ∀ d : Fin n → ℝ,
      ⟪z, Matrix.toEuclideanLin (U * Matrix.diagonal d * Uᵀ) z⟫_ℝ =
        ∑ i : Fin n, (c i) ^ 2 * d i := by
    intro d
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin (Uᵀ) (Matrix.diagonal d) z
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
    rw [← h, real_inner_comm]
    simpa [c, Real.norm_eq_abs, sq_abs] using
      Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d c
  have hB_quad : ⟪z, Matrix.toEuclideanLin B z⟫_ℝ =
      ∑ i : Fin n, (c i) ^ 2 * hH.eigenvalues i := by
    rw [← hquad_diag]; congr 3; exact spectral_theorem_real hH
  have hexp_quad : ⟪z, Matrix.toEuclideanLin (NormedSpace.exp ((-t) • B)) z⟫_ℝ =
      ∑ i : Fin n, (c i) ^ 2 * Real.exp (-hH.eigenvalues i * t) := by
    rw [exp_neg_smul_eq_spectral t hH]; exact hquad_diag _
  let w : Fin n → ℝ := fun i ↦ (c i) ^ 2 / ‖z‖ ^ 2
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i :=
    fun _ _ ↦ div_nonneg (sq_nonneg _) hz_sq_pos.le
  have hw1 : ∑ i : Fin n, w i = 1 := by simp [w, ← Finset.sum_div, hc_sq, div_self hz_sq_pos.ne']
  have hjensen := ConvexOn.map_sum_le convexOn_exp hw0 hw1
    (fun i _ ↦ mem_univ (-hH.eigenvalues i * t))
  simp only [smul_eq_mul] at hjensen
  have harg : ∑ i : Fin n, w i * (-hH.eigenvalues i * t) =
      -t * (⟪z, Matrix.toEuclideanLin B z⟫_ℝ / ‖z‖ ^ 2) := by
    rw [hB_quad, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; ring
  have hrhs_sum : ∑ i : Fin n, w i * Real.exp (-hH.eigenvalues i * t) =
      ⟪z, Matrix.toEuclideanLin (NormedSpace.exp ((-t) • B)) z⟫_ℝ / ‖z‖ ^ 2 := by
    rw [hexp_quad, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; ring
  rw [harg, hrhs_sum, le_div_iff₀ hz_sq_pos] at hjensen
  have hmul : ‖z‖ * (‖z‖ * Real.exp (-t * (⟪z, Matrix.toEuclideanLin B z⟫_ℝ / ‖z‖ ^ 2))) ≤
      ‖z‖ * ‖Matrix.toEuclideanLin (NormedSpace.exp ((-t) • B)) z‖ :=
    (by ring : ‖z‖ * (‖z‖ * _) = _ * ‖z‖ ^ 2).trans_le (hjensen.trans (real_inner_le_norm _ _))
  exact le_of_mul_le_mul_left hmul hz_pos

/-! ### 3. PSD Matrix Square Root and Subspace Sylvester Perturbation -/

/-- Matrix square root of a symmetric positive-semidefinite matrix via `cfc Real.sqrt`. -/
noncomputable def psdSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cfc Real.sqrt A

/-- Symmetry of `psdSqrt A` for PSD $A$. -/
theorem isSymm_psdSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (psdSqrt A).IsSymm := by
  rw [Matrix.IsSymm, psdSqrt, cfc_eq_spectral_real hA.isHermitian Real.sqrt]
  simp [Matrix.mul_assoc]

/-- Positive semidefiniteness of `psdSqrt A` for PSD $A$. -/
theorem posSemidef_psdSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (psdSqrt A).PosSemidef := by
  rw [psdSqrt, cfc_eq_spectral_real hA.isHermitian Real.sqrt,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _).mul_mul_conjTranspose_same _

/-- Square-root identity `psdSqrt A * psdSqrt A = A` for PSD $A$. -/
theorem psdSqrt_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    psdSqrt A * psdSqrt A = A := by
  set U := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨_, hUtU⟩ := unitary_mul_transpose hA.isHermitian.eigenvectorUnitary
  rw [psdSqrt, cfc_eq_spectral_real hA.isHermitian Real.sqrt]
  calc (U * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ) *
        (U * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ)
      = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) *
          (Uᵀ * U) * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i))) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by
        rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 3; funext i; exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    _ = A := (spectral_theorem_real hA.isHermitian).symm

/-- Minimum strictly positive eigenvalue of $B \in \mathbb{R}^{n \times n}$ when $B$ is symmetric
and possesses a positive eigenvalue, and $1$ otherwise (including $B = 0$). -/
noncomputable def posEigenMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  @dite ℝ B.IsHermitian (Classical.propDecidable _)
    (fun hH ↦
      let s := @Finset.filter (Fin n) (fun i ↦ 0 < hH.eigenvalues i)
        (fun _ ↦ Classical.propDecidable _) Finset.univ
      @dite ℝ s.Nonempty (Classical.propDecidable _)
        (fun hs ↦ s.inf' hs (fun i ↦ hH.eigenvalues i))
        (fun _ ↦ 1))
    (fun _ ↦ 1)

/-- `posEigenMin B` is strictly positive for every matrix $B$. -/
theorem posEigenMin_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : 0 < posEigenMin B := by
  classical
  dsimp [posEigenMin]; split_ifs with hH hs
  · exact (Finset.lt_inf'_iff _).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  · exact zero_lt_one
  · exact zero_lt_one

/-- On the zero matrix, `posEigenMin 0 = 1`. -/
@[simp]
theorem posEigenMin_zero {n : ℕ} : posEigenMin (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  classical
  have hH : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := Matrix.isHermitian_zero
  rw [posEigenMin, dite_eq_left_of_eq_true (eq_true hH)]
  have heig : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr rfl
  simp [heig]

private lemma posEigenMin_le_of_eigenvalue_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hH : B.IsHermitian) {j : Fin n} (hj : 0 < hH.eigenvalues j) :
    posEigenMin B ≤ hH.eigenvalues j := by
  classical
  have hmem : j ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < hH.eigenvalues i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hs : (Finset.univ.filter (fun i : Fin n ↦ 0 < hH.eigenvalues i)).Nonempty := ⟨j, hmem⟩
  rw [posEigenMin, dite_eq_left_of_eq_true (eq_true hH)]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  exact Finset.inf'_le _ hmem

section SylvesterPerturbation

open scoped Matrix.Norms.Frobenius

private lemma frobenius_sq_eq_sum_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply, sq]

private lemma frobenius_sq_orthogonal_conj {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hUUt : U * Uᵀ = 1) (hVVt : V * Vᵀ = 1) (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖Uᵀ * X * V‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  calc ((Uᵀ * X * V)ᵀ * (Uᵀ * X * V)).trace
      = ((Vᵀ * (Xᵀ * (U * Uᵀ) * X)) * V).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (V * (Vᵀ * (Xᵀ * X))).trace := by rw [hUUt, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = (Xᵀ * X).trace := by rw [← Matrix.mul_assoc, hVVt, Matrix.one_mul]

/-- **Subspace Sylvester perturbation for PSD matrix square roots**: if $A, B$ are positive
semidefinite and $\ker B \subseteq \ker A$, then
$\|\sqrt{A} - \sqrt{B}\|_F \le (\sqrt{\mathrm{posEigenMin}(B)})^{-1} \|A - B\|_F$. -/
theorem frobenius_psdSqrt_sub_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ w : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin B w = 0 → Matrix.toEuclideanLin A w = 0) :
    ‖psdSqrt A - psdSqrt B‖ ≤ (Real.sqrt (posEigenMin B))⁻¹ * ‖A - B‖ := by
  set U := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set V := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set α : Fin n → ℝ := hA.isHermitian.eigenvalues
  set β : Fin n → ℝ := hB.isHermitian.eigenvalues
  obtain ⟨hUUt, hUtU⟩ := unitary_mul_transpose hA.isHermitian.eigenvectorUnitary
  obtain ⟨hVVt, hVtV⟩ := unitary_mul_transpose hB.isHermitian.eigenvectorUnitary
  set C : Matrix (Fin n) (Fin n) ℝ := Uᵀ * V
  have hconj : ∀ (f g : ℝ → ℝ),
      Uᵀ * (U * Matrix.diagonal (fun i ↦ f (α i)) * Uᵀ -
          V * Matrix.diagonal (fun j ↦ g (β j)) * Vᵀ) * V =
        Matrix.diagonal (f ∘ α) * C - C * Matrix.diagonal (g ∘ β) := by
    intro f g; rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : Uᵀ * (U * Matrix.diagonal (fun i ↦ f (α i)) * Uᵀ) * V =
        Matrix.diagonal (f ∘ α) * C := by
      calc Uᵀ * (U * Matrix.diagonal (fun i ↦ f (α i)) * Uᵀ) * V
          = (Uᵀ * U) * Matrix.diagonal (f ∘ α) * (Uᵀ * V) := by simp only [Matrix.mul_assoc]; rfl
        _ = Matrix.diagonal (f ∘ α) * C := by rw [hUtU, Matrix.one_mul]
    have h2 : Uᵀ * (V * Matrix.diagonal (fun j ↦ g (β j)) * Vᵀ) * V =
        C * Matrix.diagonal (g ∘ β) := by
      calc Uᵀ * (V * Matrix.diagonal (fun j ↦ g (β j)) * Vᵀ) * V
          = (Uᵀ * V) * Matrix.diagonal (g ∘ β) * (Vᵀ * V) := by simp only [Matrix.mul_assoc]; rfl
        _ = C * Matrix.diagonal (g ∘ β) := by rw [hVtV, Matrix.mul_one]
    rw [h1, h2]
  set M := Matrix.diagonal (Real.sqrt ∘ α) * C - C * Matrix.diagonal (Real.sqrt ∘ β)
  set N := Matrix.diagonal α * C - C * Matrix.diagonal β
  have hM_eq : Uᵀ * (psdSqrt A - psdSqrt B) * V = M := by
    rw [psdSqrt, psdSqrt, cfc_eq_spectral_real hA.isHermitian,
      cfc_eq_spectral_real hB.isHermitian]
    exact hconj Real.sqrt Real.sqrt
  have hN_eq : Uᵀ * (A - B) * V = N := by
    rw [show A - B = U * Matrix.diagonal α * Uᵀ - V * Matrix.diagonal β * Vᵀ from
      congrArg₂ (· - ·) (spectral_theorem_real hA.isHermitian)
        (spectral_theorem_real hB.isHermitian)]
    exact hconj id id
  have hzero_col : ∀ j : Fin n, β j = 0 → ∀ i : Fin n, α i * C i j = 0 := by
    intro j hβ0 i
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    let vj : EuclideanSpace ℝ (Fin n) := V.toEuclideanLin ej
    have hBv : B.toEuclideanLin vj = 0 := by
      ext k
      simp only [vj, ej, V, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        PiLp.ofLp_single, WithLp.ofLp_zero, Pi.zero_apply]
      rw [Matrix.mulVec_single_one, hB.isHermitian.eigenvectorUnitary_col_eq,
        hB.isHermitian.mulVec_eigenvectorBasis, show hB.isHermitian.eigenvalues j = 0 from hβ0,
        zero_smul, Pi.zero_apply]
    have hUtAv : (Uᵀ * A * V).toEuclideanLin ej = 0 := by
      simp [vj, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, hker vj hBv]
    have hUtAV_eq : Uᵀ * A * V = Matrix.diagonal α * C := by
      rw [show Uᵀ * A * V = Uᵀ * (U * Matrix.diagonal α * Uᵀ) * V from
        congrArg (fun X ↦ Uᵀ * X * V) (spectral_theorem_real hA.isHermitian)]
      calc Uᵀ * (U * Matrix.diagonal α * Uᵀ) * V = (Uᵀ * U) * Matrix.diagonal α * (Uᵀ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal α * C := by rw [hUtU, Matrix.one_mul]
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hUtAv
    rw [hUtAV_eq] at hi
    simp only [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.diagonal_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hi
    exact hi
  have hentry : ∀ i j : Fin n, posEigenMin B * (M i j) ^ 2 ≤ (N i j) ^ 2 := by
    intro i j
    have hMij : M i j = (Real.sqrt (α i) - Real.sqrt (β j)) * C i j := by
      simp only [M, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Function.comp_apply]; ring
    have hNij : N i j = (α i - β j) * C i j := by
      simp only [N, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    rcases eq_or_lt_of_le (hB.eigenvalues_nonneg j) with hβ0 | hβpos
    · have hM0 : M i j = 0 := by
        rcases mul_eq_zero.mp (hzero_col j hβ0.symm i) with hα0 | hC0
        · rw [hMij, hα0, show β j = 0 from hβ0.symm]; simp
        · rw [hMij, hC0, mul_zero]
      rw [hM0]; simp [sq_nonneg]
    · have hsum_ge : Real.sqrt (posEigenMin B) ≤ Real.sqrt (α i) + Real.sqrt (β j) :=
        (Real.sqrt_le_sqrt (posEigenMin_le_of_eigenvalue_pos hB.isHermitian hβpos)).trans
          (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      have hprod : (Real.sqrt (α i) + Real.sqrt (β j)) * M i j = N i j := by
        rw [hMij, hNij, ← mul_assoc, ← sq_sub_sq,
          Real.sq_sqrt (hA.eigenvalues_nonneg i), Real.sq_sqrt (hB.eigenvalues_nonneg j)]
      calc posEigenMin B * (M i j) ^ 2 = (Real.sqrt (posEigenMin B)) ^ 2 * (M i j) ^ 2 := by
            rw [Real.sq_sqrt (posEigenMin_pos B).le]
        _ ≤ (Real.sqrt (α i) + Real.sqrt (β j)) ^ 2 * (M i j) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum_ge 2)
              (sq_nonneg _)
        _ = (N i j) ^ 2 := by rw [← mul_pow, hprod]
  have hsum_sq : posEigenMin B * ‖psdSqrt A - psdSqrt B‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
    rw [← frobenius_sq_orthogonal_conj hUUt hVVt (psdSqrt A - psdSqrt B), hM_eq,
      ← frobenius_sq_orthogonal_conj hUUt hVVt (A - B), hN_eq,
      frobenius_sq_eq_sum_sq, frobenius_sq_eq_sum_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hentry i j
  have hp : 0 < posEigenMin B := posEigenMin_pos B
  have hsq : ‖psdSqrt A - psdSqrt B‖ ^ 2 ≤ ((Real.sqrt (posEigenMin B))⁻¹ * ‖A - B‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hp.le, ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
    exact hsum_sq
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)) hsq

end SylvesterPerturbation

end Papers.arxiv_2509_24544
