module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Kodali, Kartick Ramakrishnan, Phani
   Motamarri, "Residual-based Chebyshev filtered subspace iteration for sparse Hermitian
   eigenvalue problems tolerant to inexact matrix-vector products", arXiv:2503.22652 (v5),
   https://arxiv.org/abs/2503.22652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22652/README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Matrix Multiplication Bounds and Three-Term Error Recurrences

This module formalizes the floating-point matrix-multiplication error bounds and the three-term
matrix recurrence stability estimate used in the inexact ChFSI and R-ChFSI analyses:

1. **Spectral-norm floating-point matrix multiplication bounds**: `fpErrorMatmul_real`
   (Higham's bound $\|H X - \mathrm{fl}(H X)\|_2 \le \frac{m^2 u}{1 - m u} \|H\|_2 \|X\|_2$ for
   dense real matrix multiplication `FloatingPoint.flMatMul`) and `fpErrorMatmul_complex`
   (Higham's Gauss 3-multiplication bound for dense complex matrix multiplication
   `FloatingPoint.flGaussMatMul`), together with general entrywise-to-spectral transfer
   `fpErrorMatmul_of_entryAbs_bound`.
2. **Banach perturbation stability for approximate inverses**:
   `l2_opNorm_le_two_mul_of_norm_inv_sub_le`
   showing that $\|B\| \|D^{-1} - B^{-1}\| \le 1/2$ implies $\|D\| \le 2 \|B\|$.
3. **Three-term error recurrence bound**: `errRecStepMat`, `errRecG0`, `errRecG1`, and
   `norm_errRec_le` / `norm_errRec_le_const` proving
   $\|\Delta_{k+1}\| \le g_k^0 (\|\Delta_0\| + \|\Delta_1\| + g_k^1 h_1)$ for
   $\Delta_{k+1} = a_k H \Delta_k + b_k \Delta_k + c_k \Delta_{k-1} + a_k e_k$.

## Main declarations

* `Papers.«arxiv-2503.22652».l2_opNorm_le_l2_opNorm_entryAbs`,
  `Papers.«arxiv-2503.22652».l2_opNorm_entryAbs_le_sqrt_mul`,
  `Papers.«arxiv-2503.22652».fpErrorMatmul_of_entryAbs_bound`,
  `Papers.«arxiv-2503.22652».fpErrorMatmul_real`,
  `Papers.«arxiv-2503.22652».fpErrorMatmul_complex`.
* `Papers.«arxiv-2503.22652».l2_opNorm_le_two_mul_of_norm_inv_sub_le`.
* `Papers.«arxiv-2503.22652».errRecStepMat`, `Papers.«arxiv-2503.22652».errRecG0`,
  `Papers.«arxiv-2503.22652».errRecG1`, `Papers.«arxiv-2503.22652».one_le_errRecG0`,
  `Papers.«arxiv-2503.22652».errRecG0_nonneg`, `Papers.«arxiv-2503.22652».errRecG1_nonneg`,
  `Papers.«arxiv-2503.22652».norm_errRec_le`, `Papers.«arxiv-2503.22652».norm_errRec_le_const`.

## Source correspondence

Formalizes Lemma A.1 (`lem:FPErrorMatmul`, Appendix A) and Lemma A.2 (`thm:errGen`, Appendix A)
from `arXiv:2503.22652v5`, together with the approximate-inverse operator-norm bound used in
Theorem 3.2 (`thm:deltaNChFSI`) and Theorem 3.4 (`thm:dkboundGen`). Note that in Appendix A
(`thm:errGen`, line 734), the intermediate display omits the factor $|a_k|$ on $h_0$, while the step
matrix $F_k$ (line 741) and final bound (line 765) use the exact coefficient
$|a_k| \|H\| + |b_k| + |a_k| h_0$, as implemented in `errRecStepMat` and `norm_errRec_le`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2503_22652

/-! ### Entrywise-to-spectral norm inequalities and Lemma A.2 -/

section FPError

private lemma l2_opNorm_le_bound {p q : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin p) (Fin q) 𝕜) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : EuclideanSpace 𝕜 (Fin q), ‖A.toEuclideanLin v‖ ≤ c * ‖v‖) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma norm_toEuclideanLin_le {p q : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin p) (Fin q) 𝕜) (v : EuclideanSpace 𝕜 (Fin q)) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ :=
  A.l2_opNorm_mulVec v

private lemma norm_real_smul_matrix {p q : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (r : ℝ) (M : Matrix (Fin p) (Fin q) 𝕜) : ‖r • M‖ = |r| * ‖M‖ := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r M, norm_smul, RCLike.norm_ofReal]

/-- Entrywise absolute value does not decrease the `ℓ₂` operator norm: `‖A‖ ≤ ‖entryAbs A‖`. -/
theorem l2_opNorm_le_l2_opNorm_entryAbs {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A‖ ≤ ‖Matrix.entryAbs A‖ := by
  refine l2_opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let vAbs : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun j ↦ |v.ofLp j|)
  have hvAbs_norm : ‖vAbs‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [vAbs]
  have hcomp : ∀ i : Fin p, ‖(A.toEuclideanLin v).ofLp i‖ ≤
      ‖((Matrix.entryAbs A).toEuclideanLin vAbs).ofLp i‖ := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, vAbs, Matrix.entryAbs_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _).trans_le ?_
    exact le_abs_self _
  have hvec : ‖A.toEuclideanLin v‖ ≤ ‖(Matrix.entryAbs A).toEuclideanLin vAbs‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using hcomp i)
  exact hvec.trans ((norm_toEuclideanLin_le (Matrix.entryAbs A) vAbs).trans_eq (by rw [hvAbs_norm]))

/-- Monotonicity of `ℓ₂` operator norm under entrywise absolute-value bounds. -/
theorem l2_opNorm_mono_of_entryAbs_le {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℝ}
    (h : ∀ i j, Matrix.entryAbs A i j ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  refine (l2_opNorm_le_l2_opNorm_entryAbs A).trans ?_
  refine l2_opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let vAbs : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun j ↦ |v.ofLp j|)
  have hvAbs_norm : ‖vAbs‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [vAbs]
  have hvec : ‖(Matrix.entryAbs A).toEuclideanLin v‖ ≤ ‖B.toEuclideanLin vAbs‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi : |∑ j : Fin q, Matrix.entryAbs A i j * v.ofLp j| ≤
        ∑ j : Fin q, B i j * |v.ofLp j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Matrix.entryAbs_nonneg A i j)]
      exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
    have hle : |∑ j : Fin q, Matrix.entryAbs A i j * v.ofLp j| ≤
        abs (∑ j : Fin q, B i j * |v.ofLp j|) := hi.trans (le_abs_self _)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, vAbs,
      Real.norm_eq_abs] using sq_le_sq.mpr (by simpa [abs_abs] using hle)
  exact hvec.trans ((norm_toEuclideanLin_le B vAbs).trans_eq (by rw [hvAbs_norm]))

/-- Row-sum Cauchy–Schwarz bound: `‖entryAbs A‖ ≤ √p * ‖A‖` for `A : Matrix (Fin p) (Fin q) ℝ`. -/
theorem l2_opNorm_entryAbs_le_sqrt_mul {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖Matrix.entryAbs A‖ ≤ √(p : ℝ) * ‖A‖ := by
  refine l2_opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [EuclideanSpace.norm_eq]
  have hrow : ∀ i : Fin p, ‖((Matrix.entryAbs A).toEuclideanLin v).ofLp i‖ ^ 2 ≤
      ‖A‖ ^ 2 * ‖v‖ ^ 2 := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, Matrix.entryAbs_apply, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun j ↦ |A i j|) (fun j ↦ v.ofLp j)
    have hrow_norm : ∑ j : Fin q, |A i j| ^ 2 ≤ ‖A‖ ^ 2 := by
      let ei : EuclideanSpace ℝ (Fin p) := PiLp.single 2 i 1
      have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
      have hvec_eq : ∑ j : Fin q, |A i j| ^ 2 = ‖Aᵀ.toEuclideanLin ei‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp : (Aᵀ.toEuclideanLin ei).ofLp j = A i j := by
          change (Aᵀ *ᵥ ei.ofLp) j = A i j
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
          · simp [ei]
          · intro b _ hb
            simp [ei, hb]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hcomp, Real.norm_eq_abs]
      rw [hvec_eq]
      have hAT : Aᵀ = Aᴴ := rfl
      have hle : ‖Aᵀ.toEuclideanLin ei‖ ≤ ‖A‖ := by
        calc
          ‖Aᵀ.toEuclideanLin ei‖ ≤ ‖Aᵀ‖ * ‖ei‖ := norm_toEuclideanLin_le Aᵀ ei
          _ = ‖A‖ := by rw [hei, mul_one, hAT, Matrix.l2_opNorm_conjTranspose]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hv_sq : ∑ j : Fin q, v.ofLp j ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs]
    calc
      (∑ j : Fin q, |A i j| * v.ofLp j) ^ 2 ≤
          (∑ j : Fin q, |A i j| ^ 2) * (∑ j : Fin q, v.ofLp j ^ 2) := hcs
      _ ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul hrow_norm hv_sq.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hsum : ∑ i : Fin p, ‖((Matrix.entryAbs A).toEuclideanLin v).ofLp i‖ ^ 2 ≤
      (p : ℝ) * (‖A‖ ^ 2 * ‖v‖ ^ 2) := by
    calc
      ∑ i : Fin p, ‖((Matrix.entryAbs A).toEuclideanLin v).ofLp i‖ ^ 2 ≤
          ∑ _i : Fin p, ‖A‖ ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (p : ℝ) * (‖A‖ ^ 2 * ‖v‖ ^ 2) := by simp
  calc
    √(∑ i : Fin p, ‖((Matrix.entryAbs A).toEuclideanLin v).ofLp i‖ ^ 2) ≤
        √((p : ℝ) * (‖A‖ ^ 2 * ‖v‖ ^ 2)) := Real.sqrt_le_sqrt hsum
    _ = √(p : ℝ) * (‖A‖ * ‖v‖) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = √(p : ℝ) * ‖A‖ * ‖v‖ := by ring

/-- Real-part matrix operator norm is bounded by the complex matrix operator norm. -/
theorem l2_opNorm_map_re_le {p q : ℕ} (Z : Matrix (Fin p) (Fin q) ℂ) :
    ‖Z.map Complex.re‖ ≤ ‖Z‖ := by
  refine l2_opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let vC : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 (fun j ↦ (v.ofLp j : ℂ))
  have hvC_norm : ‖vC‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [vC]
  have hvec : ‖(Z.map Complex.re).toEuclideanLin v‖ ≤ ‖Z.toEuclideanLin vC‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hre : (((Z.map Complex.re).toEuclideanLin v).ofLp i) =
        ((Z.toEuclideanLin vC).ofLp i).re := by
      simp [vC, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Complex.re_sum]
    rw [hre]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm ((Z.toEuclideanLin vC).ofLp i)) 2
  exact hvec.trans ((norm_toEuclideanLin_le Z vC).trans_eq (by rw [hvC_norm]))

/-- Imaginary-part matrix operator norm is bounded by the complex matrix operator norm. -/
theorem l2_opNorm_map_im_le {p q : ℕ} (Z : Matrix (Fin p) (Fin q) ℂ) :
    ‖Z.map Complex.im‖ ≤ ‖Z‖ := by
  have him : Z.map Complex.im = ((-Complex.I) • Z).map Complex.re := by
    ext i j; simp
  rw [him]
  exact (l2_opNorm_map_re_le ((-Complex.I) • Z)).trans_eq (by simp [norm_smul])

/-- Splitting `ofReIm A B = A + i B` bounds `‖ofReIm A B‖ ≤ ‖A‖ + ‖B‖`. -/
theorem l2_opNorm_ofReIm_le {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    ‖Matrix.ofReIm A B‖ ≤ ‖A‖ + ‖B‖ := by
  have hreal : ∀ M : Matrix (Fin p) (Fin q) ℝ, ‖M.map Complex.ofReal‖ = ‖M‖ := fun M ↦ by
    refine le_antisymm ?_ ?_
    · refine l2_opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      let vRe : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun j ↦ (v.ofLp j).re)
      let vIm : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun j ↦ (v.ofLp j).im)
      have hv_sq : ‖vRe‖ ^ 2 + ‖vIm‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [vRe, vIm, Real.norm_eq_abs, sq_abs]
        ring
      have hout : ‖(M.map Complex.ofReal).toEuclideanLin v‖ ^ 2 =
          ‖M.toEuclideanLin vRe‖ ^ 2 + ‖M.toEuclideanLin vIm‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hre : (((M.map Complex.ofReal).toEuclideanLin v).ofLp i).re =
            (M.toEuclideanLin vRe).ofLp i := by
          simp [vRe, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Complex.re_sum]
        have him : (((M.map Complex.ofReal).toEuclideanLin v).ofLp i).im =
            (M.toEuclideanLin vIm).ofLp i := by
          simp [vIm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Complex.im_sum]
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply,
          hre, him]
        simp [sq]
      have hsq : ‖(M.map Complex.ofReal).toEuclideanLin v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
        calc
          ‖(M.map Complex.ofReal).toEuclideanLin v‖ ^ 2 =
              ‖M.toEuclideanLin vRe‖ ^ 2 + ‖M.toEuclideanLin vIm‖ ^ 2 := hout
          _ ≤ (‖M‖ * ‖vRe‖) ^ 2 + (‖M‖ * ‖vIm‖) ^ 2 :=
              add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le M vRe) 2)
                (pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le M vIm) 2)
          _ = ‖M‖ ^ 2 * (‖vRe‖ ^ 2 + ‖vIm‖ ^ 2) := by ring
          _ = (‖M‖ * ‖v‖) ^ 2 := by rw [hv_sq]; ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    · have heq : (M.map Complex.ofReal).map Complex.re = M := by ext i j; simp
      simpa [heq] using l2_opNorm_map_re_le (M.map Complex.ofReal)
  have hdecomp : Matrix.ofReIm A B =
      A.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
    ext i j; simp [Complex.ext_iff]
  rw [hdecomp]
  calc
    ‖A.map Complex.ofReal + Complex.I • B.map Complex.ofReal‖ ≤
        ‖A.map Complex.ofReal‖ + ‖Complex.I • B.map Complex.ofReal‖ := norm_add_le _ _
    _ = ‖A‖ + ‖B‖ := by rw [hreal A, norm_smul, Complex.norm_I, one_mul, hreal B]

/-- General entrywise-to-spectral product error bound: if `|E i j| ≤ γ * (|H| |X|) i j` for all
`i, j` with `0 ≤ γ`, then `‖E‖ ≤ γ * m * ‖H‖ * ‖X‖`. -/
theorem fpErrorMatmul_of_entryAbs_bound {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin m) (Fin n) ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hE : ∀ i j, Matrix.entryAbs E i j ≤ (γ • (Matrix.entryAbs H * Matrix.entryAbs X)) i j) :
    ‖E‖ ≤ γ * (m : ℝ) * ‖H‖ * ‖X‖ := by
  have h1 : ‖E‖ ≤ ‖γ • (Matrix.entryAbs H * Matrix.entryAbs X)‖ :=
    l2_opNorm_mono_of_entryAbs_le hE
  have h2 : ‖γ • (Matrix.entryAbs H * Matrix.entryAbs X)‖ ≤
      γ * (‖Matrix.entryAbs H‖ * ‖Matrix.entryAbs X‖) := by
    rw [norm_real_smul_matrix, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left
      (Matrix.l2_opNorm_mul (Matrix.entryAbs H) (Matrix.entryAbs X)) hγ
  have hH := l2_opNorm_entryAbs_le_sqrt_mul H
  have hX := l2_opNorm_entryAbs_le_sqrt_mul X
  calc
    ‖E‖ ≤ γ * (‖Matrix.entryAbs H‖ * ‖Matrix.entryAbs X‖) := h1.trans h2
    _ ≤ γ * ((√(m : ℝ) * ‖H‖) * (√(m : ℝ) * ‖X‖)) := by
      gcongr
    _ = γ * (√(m : ℝ) * √(m : ℝ)) * ‖H‖ * ‖X‖ := by ring
    _ = γ * (m : ℝ) * ‖H‖ * ‖X‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]

private lemma one_add_pow_sub_one_le_div {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u < 1) :
    (1 + u) ^ k - 1 ≤ (k : ℝ) * u / (1 - (k : ℝ) * u) := by
  have hprod : (1 - (k : ℝ) * u) * (1 + u) ^ k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : (k : ℝ) * u < 1 := by
        have : (k : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u := by
          push_cast; nlinarith
        linarith
      have hstep : (1 - ((k + 1 : ℕ) : ℝ) * u) * (1 + u) ≤ 1 - (k : ℝ) * u := by
        push_cast; nlinarith [sq_nonneg u]
      calc
        (1 - ((k + 1 : ℕ) : ℝ) * u) * (1 + u) ^ (k + 1) =
            ((1 - ((k + 1 : ℕ) : ℝ) * u) * (1 + u)) * (1 + u) ^ k := by rw [pow_succ]; ring
        _ ≤ (1 - (k : ℝ) * u) * (1 + u) ^ k :=
            mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith) k)
        _ ≤ 1 := ih hk1
  have hden : 0 < 1 - (k : ℝ) * u := sub_pos.mpr hku
  have hle : (1 + u) ^ k ≤ 1 / (1 - (k : ℝ) * u) := (le_div_iff₀' hden).mpr hprod
  calc
    (1 + u) ^ k - 1 ≤ 1 / (1 - (k : ℝ) * u) - 1 := sub_le_sub_right hle 1
    _ = (k : ℝ) * u / (1 - (k : ℝ) * u) := by field_simp [hden.ne']; ring

/-- Spectral-norm Higham bound for dense real floating-point matrix multiplication: for `0 ≤ u`
with `m * u < 1` and rounding perturbations bounded by `u`,
`‖H * X - flMatMul H X δ η‖ ≤ (m^2 * u / (1 - m * u)) * ‖H‖ * ‖X‖`. -/
theorem fpErrorMatmul_real {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (δ η : Fin m → Fin n → Fin m → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1)
    (hδ : ∀ i j k, |δ i j k| ≤ u) (hη : ∀ i j k, |η i j k| ≤ u) :
    ‖H * X - FloatingPoint.flMatMul H X δ η‖ ≤
      ((m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u)) * ‖H‖ * ‖X‖ := by
  have hγ : 0 ≤ (1 + u) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have h1 := fpErrorMatmul_of_entryAbs_bound H X (H * X - FloatingPoint.flMatMul H X δ η) hγ
    (FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul H X δ η hu hδ hη)
  have h2 := one_add_pow_sub_one_le_div hu hmu
  have hden : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hmu
  calc
    ‖H * X - FloatingPoint.flMatMul H X δ η‖ ≤ ((1 + u) ^ m - 1) * (m : ℝ) * ‖H‖ * ‖X‖ := h1
    _ ≤ ((m : ℝ) * u / (1 - (m : ℝ) * u)) * (m : ℝ) * ‖H‖ * ‖X‖ := by gcongr
    _ = ((m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u)) * ‖H‖ * ‖X‖ := by ring

/-- Spectral-norm Higham bound for dense complex Gauss 3-multiplication: for `0 ≤ u` with
`(m + 4) * u < 1` and rounding schedule `ρ.BoundedBy u`,
`‖H * X - flGaussMatMul ...‖ ≤ (12 * m * (m + 4) * u / (1 - (m + 4) * u)) * ‖H‖ * ‖X‖`. -/
theorem fpErrorMatmul_complex {m n : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin n) ℂ) (ρ : FloatingPoint.GaussMatMulRound (Fin m) (Fin n) m)
    {u : ℝ} (hu : 0 ≤ u) (hmu : ((m + 4 : ℕ) : ℝ) * u < 1) (hρ : ρ.BoundedBy u) :
    ‖H * X - FloatingPoint.flGaussMatMul
        (H.map Complex.re) (H.map Complex.im) (X.map Complex.re) (X.map Complex.im) ρ‖ ≤
      (12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u)) * ‖H‖ * ‖X‖ := by
  let A : Matrix (Fin m) (Fin m) ℝ := H.map Complex.re
  let B : Matrix (Fin m) (Fin m) ℝ := H.map Complex.im
  let C : Matrix (Fin m) (Fin n) ℝ := X.map Complex.re
  let D : Matrix (Fin m) (Fin n) ℝ := X.map Complex.im
  have hH_eq : H = Matrix.ofReIm A B := (Matrix.ofReIm_re_im H).symm
  have hX_eq : X = Matrix.ofReIm C D := (Matrix.ofReIm_re_im X).symm
  let E_re : Matrix (Fin m) (Fin n) ℝ :=
    FloatingPoint.complexMatMulRe A B C D - FloatingPoint.flGaussMatMulRe A B C D ρ
  let E_im : Matrix (Fin m) (Fin n) ℝ :=
    FloatingPoint.complexMatMulIm A B C D - FloatingPoint.flGaussMatMulIm A B C D ρ
  have herr_eq : H * X - FloatingPoint.flGaussMatMul A B C D ρ = Matrix.ofReIm E_re E_im := by
    rw [hH_eq, hX_eq, ← FloatingPoint.ofReIm_complexMatMul, FloatingPoint.flGaussMatMul_def,
      Matrix.ofReIm_sub]
  let M_all : Matrix (Fin m) (Fin n) ℝ :=
    (Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D) +
      Matrix.entryAbs A * Matrix.entryAbs C + Matrix.entryAbs B * Matrix.entryAbs D
  let c : ℝ := (1 + u) ^ (m + 4) - 1
  have hc : 0 ≤ c := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hRe_entry : ∀ i j, Matrix.entryAbs E_re i j ≤ (c • M_all) i j := fun i j ↦ by
    have h1 := FloatingPoint.entryAbs_complexMatMulRe_sub_flGaussMatMulRe_le_mul A B C D ρ hu hρ i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h1 ⊢
    have hpow : (1 + u) ^ (m + 1) ≤ (1 + u) ^ (m + 4) := pow_le_pow_right₀ (by linarith) (by omega)
    have hAC_nn : 0 ≤ (Matrix.entryAbs A * Matrix.entryAbs C) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Matrix.entryAbs_nonneg A i k)
        (Matrix.entryAbs_nonneg C k j)
    have hBD_nn : 0 ≤ (Matrix.entryAbs B * Matrix.entryAbs D) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Matrix.entryAbs_nonneg B i k)
        (Matrix.entryAbs_nonneg D k j)
    have hP3_nn : 0 ≤ ((Matrix.entryAbs A + Matrix.entryAbs B) *
        (Matrix.entryAbs C + Matrix.entryAbs D)) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (add_nonneg (Matrix.entryAbs_nonneg A i k) (Matrix.entryAbs_nonneg B i k))
        (add_nonneg (Matrix.entryAbs_nonneg C k j) (Matrix.entryAbs_nonneg D k j))
    calc
      Matrix.entryAbs E_re i j ≤ ((1 + u) ^ (m + 1) - 1) *
          ((Matrix.entryAbs A * Matrix.entryAbs C) i j +
            (Matrix.entryAbs B * Matrix.entryAbs D) i j) := h1
      _ ≤ c * ((Matrix.entryAbs A * Matrix.entryAbs C) i j +
          (Matrix.entryAbs B * Matrix.entryAbs D) i j) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hAC_nn hBD_nn)
      _ ≤ c * M_all i j := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        dsimp only [M_all]
        simp only [Matrix.add_apply]
        linarith
  have hIm_entry : ∀ i j, Matrix.entryAbs E_im i j ≤ (c • M_all) i j :=
    FloatingPoint.entryAbs_complexMatMulIm_sub_flGaussMatMulIm_le_mul A B C D ρ hu hρ
  have hMall_norm : ‖M_all‖ ≤ 6 * (m : ℝ) * ‖H‖ * ‖X‖ := by
    have hA_le : ‖Matrix.entryAbs A‖ ≤ √(m : ℝ) * ‖H‖ :=
      (l2_opNorm_entryAbs_le_sqrt_mul A).trans
        (mul_le_mul_of_nonneg_left (l2_opNorm_map_re_le H) (Real.sqrt_nonneg _))
    have hB_le : ‖Matrix.entryAbs B‖ ≤ √(m : ℝ) * ‖H‖ :=
      (l2_opNorm_entryAbs_le_sqrt_mul B).trans
        (mul_le_mul_of_nonneg_left (l2_opNorm_map_im_le H) (Real.sqrt_nonneg _))
    have hC_le : ‖Matrix.entryAbs C‖ ≤ √(m : ℝ) * ‖X‖ :=
      (l2_opNorm_entryAbs_le_sqrt_mul C).trans
        (mul_le_mul_of_nonneg_left (l2_opNorm_map_re_le X) (Real.sqrt_nonneg _))
    have hD_le : ‖Matrix.entryAbs D‖ ≤ √(m : ℝ) * ‖X‖ :=
      (l2_opNorm_entryAbs_le_sqrt_mul D).trans
        (mul_le_mul_of_nonneg_left (l2_opNorm_map_im_le X) (Real.sqrt_nonneg _))
    have hAB_le : ‖Matrix.entryAbs A + Matrix.entryAbs B‖ ≤ 2 * √(m : ℝ) * ‖H‖ :=
      (norm_add_le _ _).trans (by linarith)
    have hCD_le : ‖Matrix.entryAbs C + Matrix.entryAbs D‖ ≤ 2 * √(m : ℝ) * ‖X‖ :=
      (norm_add_le _ _).trans (by linarith)
    have hP3 : ‖(Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D)‖ ≤
        4 * (m : ℝ) * ‖H‖ * ‖X‖ := by
      calc
        ‖(Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D)‖ ≤
            ‖Matrix.entryAbs A + Matrix.entryAbs B‖ * ‖Matrix.entryAbs C + Matrix.entryAbs D‖ :=
          Matrix.l2_opNorm_mul _ _
        _ ≤ (2 * √(m : ℝ) * ‖H‖) * (2 * √(m : ℝ) * ‖X‖) := by gcongr
        _ = 4 * (√(m : ℝ) * √(m : ℝ)) * ‖H‖ * ‖X‖ := by ring
        _ = 4 * (m : ℝ) * ‖H‖ * ‖X‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
    have hAC : ‖Matrix.entryAbs A * Matrix.entryAbs C‖ ≤ (m : ℝ) * ‖H‖ * ‖X‖ := by
      calc
        ‖Matrix.entryAbs A * Matrix.entryAbs C‖ ≤ ‖Matrix.entryAbs A‖ * ‖Matrix.entryAbs C‖ :=
          Matrix.l2_opNorm_mul _ _
        _ ≤ (√(m : ℝ) * ‖H‖) * (√(m : ℝ) * ‖X‖) := by gcongr
        _ = (√(m : ℝ) * √(m : ℝ)) * ‖H‖ * ‖X‖ := by ring
        _ = (m : ℝ) * ‖H‖ * ‖X‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
    have hBD : ‖Matrix.entryAbs B * Matrix.entryAbs D‖ ≤ (m : ℝ) * ‖H‖ * ‖X‖ := by
      calc
        ‖Matrix.entryAbs B * Matrix.entryAbs D‖ ≤ ‖Matrix.entryAbs B‖ * ‖Matrix.entryAbs D‖ :=
          Matrix.l2_opNorm_mul _ _
        _ ≤ (√(m : ℝ) * ‖H‖) * (√(m : ℝ) * ‖X‖) := by gcongr
        _ = (√(m : ℝ) * √(m : ℝ)) * ‖H‖ * ‖X‖ := by ring
        _ = (m : ℝ) * ‖H‖ * ‖X‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
    have htri1 := norm_add_le
      ((Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D) +
        Matrix.entryAbs A * Matrix.entryAbs C)
      (Matrix.entryAbs B * Matrix.entryAbs D)
    have htri2 := norm_add_le
      ((Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D))
      (Matrix.entryAbs A * Matrix.entryAbs C)
    dsimp only [M_all]
    linarith
  have hc_le : c ≤ ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u) :=
    one_add_pow_sub_one_le_div hu hmu
  have hcM_le : ‖c • M_all‖ ≤ c * (6 * (m : ℝ) * ‖H‖ * ‖X‖) := by
    rw [norm_real_smul_matrix, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hMall_norm hc
  have hRe_norm : ‖E_re‖ ≤ c * (6 * (m : ℝ) * ‖H‖ * ‖X‖) :=
    (l2_opNorm_mono_of_entryAbs_le hRe_entry).trans hcM_le
  have hIm_norm : ‖E_im‖ ≤ c * (6 * (m : ℝ) * ‖H‖ * ‖X‖) :=
    (l2_opNorm_mono_of_entryAbs_le hIm_entry).trans hcM_le
  have hden : 0 < 1 - ((m + 4 : ℕ) : ℝ) * u := sub_pos.mpr hmu
  calc
    ‖H * X - FloatingPoint.flGaussMatMul A B C D ρ‖ = ‖Matrix.ofReIm E_re E_im‖ := by
      rw [herr_eq]
    _ ≤ ‖E_re‖ + ‖E_im‖ := l2_opNorm_ofReIm_le E_re E_im
    _ ≤ 2 * (c * (6 * (m : ℝ) * ‖H‖ * ‖X‖)) := by linarith
    _ ≤ 2 * ((((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u)) *
          (6 * (m : ℝ) * ‖H‖ * ‖X‖)) := by gcongr
    _ = (12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u)) * ‖H‖ * ‖X‖ := by
      ring

end FPError

/-! ### Banach perturbation bound for approximate inverses -/

section BanachInverse

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- If `IsUnit B`, `IsUnit D`, and `‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2`, then `‖D‖ ≤ 2 * ‖B‖`. -/
theorem l2_opNorm_le_two_mul_of_norm_inv_sub_le {B D : Matrix (Fin m) (Fin m) 𝕜}
    (hB : IsUnit B) (hD : IsUnit D) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2) :
    ‖D‖ ≤ 2 * ‖B‖ := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD
  have hBinv : IsUnit B⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det B⁻¹).2
      (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact hB_det.inv)
  have hBinv_inv : (B⁻¹)⁻¹ = B := Matrix.nonsing_inv_nonsing_inv B hB_det
  have hDinv_inv : (D⁻¹)⁻¹ = D := Matrix.nonsing_inv_nonsing_inv D hD_det
  have hlt : ‖(B⁻¹)⁻¹‖ * ‖D⁻¹ - B⁻¹‖ < 1 := by
    rw [hBinv_inv]; linarith
  have hban := (Matrix.isUnit_add_and_l2_opNorm_inv_le hBinv hlt).2
  have hsum : B⁻¹ + (D⁻¹ - B⁻¹) = D⁻¹ := add_sub_cancel _ _
  rw [hsum, hDinv_inv, hBinv_inv] at hban
  have hden : 1 / 2 ≤ 1 - ‖B‖ * ‖D⁻¹ - B⁻¹‖ := by linarith
  calc
    ‖D‖ ≤ ‖B‖ / (1 - ‖B‖ * ‖D⁻¹ - B⁻¹‖) := hban
    _ ≤ ‖B‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg B) (by norm_num) hden
    _ = 2 * ‖B‖ := by ring

end BanachInverse

/-! ### Lemma A.3: Three-term matrix recurrence error bound -/

section ErrorRecurrence

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- `2 × 2` step matrix `F_k` governing the norm propagation of the three-term error recurrence
`Δ_{k+1} = a_k H Δ_k + b_k Δ_k + c_k Δ_{k-1} + a_k e_k`. -/
def errRecStepMat (H : Matrix (Fin m) (Fin m) 𝕜) (a b c h₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![|a| * ‖H‖ + |b| + |a| * h₀, |c|], ![1, 0]]

/-- Definitional expansion of `errRecStepMat`. -/
theorem errRecStepMat_def (H : Matrix (Fin m) (Fin m) 𝕜) (a b c h₀ : ℝ) :
    errRecStepMat H a b c h₀ =
      ![![|a| * ‖H‖ + |b| + |a| * h₀, |c|], ![1, 0]] := rfl

/-- Every step matrix `errRecStepMat` has `ℓ₂` operator norm at least `1` (because its `(1, 0)`
entry equals `1`). -/
theorem one_le_l2_opNorm_errRecStepMat (H : Matrix (Fin m) (Fin m) 𝕜) (a b c h₀ : ℝ) :
    1 ≤ ‖errRecStepMat H a b c h₀‖ := by
  have h := Matrix.norm_apply_le_l2_opNorm (errRecStepMat H a b c h₀) 1 0
  simpa [errRecStepMat_def] using h

/-- Amplification product `g_k^0 = ∏_{j=1}^k ‖F_j‖` (with `g_0^0 = 1`). -/
def errRecG0 (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ‖errRecStepMat H (a (j + 1)) (b (j + 1)) (c (j + 1)) h₀‖

/-- Definitional expansion of `errRecG0`. -/
theorem errRecG0_def (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) (k : ℕ) :
    errRecG0 H a b c h₀ k =
      ∏ j ∈ Finset.range k, ‖errRecStepMat H (a (j + 1)) (b (j + 1)) (c (j + 1)) h₀‖ := rfl

/-- At `k = 0`, `errRecG0` equals `1`. -/
@[simp, grind =]
theorem errRecG0_zero (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) :
    errRecG0 H a b c h₀ 0 = 1 := by simp [errRecG0_def]

/-- Inductive step `errRecG0 ... (k + 1) = ‖F_{k+1}‖ * errRecG0 ... k`. -/
theorem errRecG0_succ (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) (k : ℕ) :
    errRecG0 H a b c h₀ (k + 1) =
      ‖errRecStepMat H (a (k + 1)) (b (k + 1)) (c (k + 1)) h₀‖ * errRecG0 H a b c h₀ k := by
  rw [errRecG0_def, errRecG0_def, Finset.prod_range_succ, mul_comm]

/-- For every `k : ℕ`, `1 ≤ errRecG0 H a b c h₀ k`. -/
theorem one_le_errRecG0 (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) (k : ℕ) :
    1 ≤ errRecG0 H a b c h₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [errRecG0_succ]
    exact one_le_mul_of_one_le_of_one_le (one_le_l2_opNorm_errRecStepMat H _ _ _ h₀) ih

/-- For every `k : ℕ`, `0 ≤ errRecG0 H a b c h₀ k`. -/
theorem errRecG0_nonneg (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) (k : ℕ) :
    0 ≤ errRecG0 H a b c h₀ k :=
  zero_le_one.trans (one_le_errRecG0 H a b c h₀ k)

/-- Inhomogeneous amplification sum `g_k^1 = ∑_{j=1}^k |a_j| / g_j^0` (with `g_0^1 = 0`). -/
def errRecG1 (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, |a (j + 1)| / errRecG0 H a b c h₀ (j + 1)

/-- Definitional expansion of `errRecG1`. -/
theorem errRecG1_def (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) (k : ℕ) :
    errRecG1 H a b c h₀ k =
      ∑ j ∈ Finset.range k, |a (j + 1)| / errRecG0 H a b c h₀ (j + 1) := rfl

/-- At `k = 0`, `errRecG1` equals `0`. -/
@[simp, grind =]
theorem errRecG1_zero (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) :
    errRecG1 H a b c h₀ 0 = 0 := by simp [errRecG1_def]

/-- For every `k : ℕ`, `0 ≤ errRecG1 H a b c h₀ k`. -/
theorem errRecG1_nonneg (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ) (h₀ : ℝ) (k : ℕ) :
    0 ≤ errRecG1 H a b c h₀ k := by
  rw [errRecG1_def]
  exact Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (errRecG0_nonneg H a b c h₀ (j + 1))

private lemma norm_pair_vec_eq (x y : ℝ) :
    ‖(WithLp.toLp 2 (![x, y]) : EuclideanSpace ℝ (Fin 2))‖ = √(x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_pair_vec_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖(WithLp.toLp 2 (![x, y]) : EuclideanSpace ℝ (Fin 2))‖ ≤ x + y := by
  rw [norm_pair_vec_eq]
  exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))

private lemma fst_le_norm_pair_vec {x y : ℝ} (hx : 0 ≤ x) :
    x ≤ ‖(WithLp.toLp 2 (![x, y]) : EuclideanSpace ℝ (Fin 2))‖ := by
  rw [norm_pair_vec_eq]
  exact (Real.sqrt_sq hx).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg y]))

/-- Step-dependent inhomogeneous three-term recurrence bound: if
`Δ_{k+1} = a_k H Δ_k + b_k Δ_k + c_k Δ_{k-1} + a_k e_k` for all `k ≥ 1` and
`‖e_k‖ ≤ h₀ ‖Δ_k‖ + h₁ k` with `0 ≤ h₁ k` for all `k ≥ 1`, then for every `k : ℕ`,
`‖Δ_{k+1}‖ ≤ g_k^0 * (‖Δ_0‖ + ‖Δ_1‖ + ∑ j ∈ range k, (|a_{j+1}| / g_{j+1}^0) * h₁ (j + 1))`. -/
theorem norm_errRec_le {H : Matrix (Fin m) (Fin m) 𝕜} {Δ e : ℕ → Matrix (Fin m) (Fin n) 𝕜}
    {a b c h₁ : ℕ → ℝ} {h₀ : ℝ}
    (hrec : ∀ k : ℕ, 1 ≤ k →
      Δ (k + 1) = a k • (H * Δ k) + b k • Δ k + c k • Δ (k - 1) + a k • e k)
    (he : ∀ k : ℕ, 1 ≤ k → ‖e k‖ ≤ h₀ * ‖Δ k‖ + h₁ k)
    (hh₁ : ∀ k : ℕ, 1 ≤ k → 0 ≤ h₁ k) (k : ℕ) :
    ‖Δ (k + 1)‖ ≤ errRecG0 H a b c h₀ k *
      (‖Δ 0‖ + ‖Δ 1‖ +
        ∑ j ∈ Finset.range k, (|a (j + 1)| / errRecG0 H a b c h₀ (j + 1)) * h₁ (j + 1)) := by
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ WithLp.toLp 2 (![‖Δ (r + 1)‖, ‖Δ r‖])
  have hd_bound : ∀ k : ℕ, ‖d k‖ ≤ errRecG0 H a b c h₀ k * (‖Δ 0‖ + ‖Δ 1‖) +
      ∑ j ∈ Finset.range k,
        (errRecG0 H a b c h₀ k / errRecG0 H a b c h₀ (j + 1)) * (|a (j + 1)| * h₁ (j + 1)) := by
    intro k
    induction k with
    | zero =>
      simp only [errRecG0_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
      dsimp only [d]
      exact (norm_pair_vec_le_add (norm_nonneg (Δ 1)) (norm_nonneg (Δ 0))).trans_eq
        (add_comm _ _)
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have hstep_norm : ‖Δ (k + 2)‖ ≤
          (|a (k + 1)| * ‖H‖ + |b (k + 1)| + |a (k + 1)| * h₀) * ‖Δ (k + 1)‖ +
            |c (k + 1)| * ‖Δ k‖ + |a (k + 1)| * h₁ (k + 1) := by
        rw [hrec (k + 1) hk1, Nat.add_sub_cancel]
        have htri : ‖a (k + 1) • (H * Δ (k + 1)) + b (k + 1) • Δ (k + 1) + c (k + 1) • Δ k +
            a (k + 1) • e (k + 1)‖ ≤
            |a (k + 1)| * ‖H‖ * ‖Δ (k + 1)‖ + |b (k + 1)| * ‖Δ (k + 1)‖ +
              |c (k + 1)| * ‖Δ k‖ + |a (k + 1)| * ‖e (k + 1)‖ := by
          have h1 := norm_add_le
            (a (k + 1) • (H * Δ (k + 1)) + b (k + 1) • Δ (k + 1) + c (k + 1) • Δ k)
            (a (k + 1) • e (k + 1))
          have h2 := norm_add_le
            (a (k + 1) • (H * Δ (k + 1)) + b (k + 1) • Δ (k + 1)) (c (k + 1) • Δ k)
          have h3 := norm_add_le (a (k + 1) • (H * Δ (k + 1))) (b (k + 1) • Δ (k + 1))
          rw [norm_real_smul_matrix] at h1
          rw [norm_real_smul_matrix] at h2
          rw [norm_real_smul_matrix, norm_real_smul_matrix] at h3
          have hHΔ : ‖H * Δ (k + 1)‖ ≤ ‖H‖ * ‖Δ (k + 1)‖ := Matrix.l2_opNorm_mul H (Δ (k + 1))
          have haH : |a (k + 1)| * ‖H * Δ (k + 1)‖ ≤ |a (k + 1)| * ‖H‖ * ‖Δ (k + 1)‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hHΔ (abs_nonneg _)
          linarith
        have he_mul : |a (k + 1)| * ‖e (k + 1)‖ ≤
            |a (k + 1)| * h₀ * ‖Δ (k + 1)‖ + |a (k + 1)| * h₁ (k + 1) := by
          calc
            |a (k + 1)| * ‖e (k + 1)‖ ≤ |a (k + 1)| * (h₀ * ‖Δ (k + 1)‖ + h₁ (k + 1)) :=
              mul_le_mul_of_nonneg_left (he (k + 1) hk1) (abs_nonneg _)
            _ = |a (k + 1)| * h₀ * ‖Δ (k + 1)‖ + |a (k + 1)| * h₁ (k + 1) := by ring
        linarith
      let F : Matrix (Fin 2) (Fin 2) ℝ :=
        errRecStepMat H (a (k + 1)) (b (k + 1)) (c (k + 1)) h₀
      let E : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![|a (k + 1)| * h₁ (k + 1), 0])
      let w : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 (![(|a (k + 1)| * ‖H‖ + |b (k + 1)| + |a (k + 1)| * h₀) * ‖Δ (k + 1)‖ +
          |c (k + 1)| * ‖Δ k‖, ‖Δ (k + 1)‖])
      have hw_eq : F.toEuclideanLin (d k) = w := by
        ext i
        fin_cases i
        · change (F *ᵥ (d k).ofLp) 0 = w.ofLp 0
          simp [F, errRecStepMat_def, d, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · change (F *ᵥ (d k).ofLp) 1 = w.ofLp 1
          simp [F, errRecStepMat_def, d, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hcomp_le : ∀ i : Fin 2, ‖(d (k + 1)).ofLp i‖ ≤ ‖(w + E).ofLp i‖ := fun i ↦ by
        fin_cases i
        · simp only [d, w, E, WithLp.ofLp_add, Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero,
            Real.norm_eq_abs, abs_norm]
          exact hstep_norm.trans (le_abs_self _)
        · simp [d, w, E]
      have hd_le_wE : ‖d (k + 1)‖ ≤ ‖w + E‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using hcomp_le i)
      have hE_norm : ‖E‖ = |a (k + 1)| * h₁ (k + 1) := by
        rw [norm_pair_vec_eq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (hh₁ (k + 1) hk1))]
      have hd_vec : ‖d (k + 1)‖ ≤ ‖F‖ * ‖d k‖ + |a (k + 1)| * h₁ (k + 1) := by
        have hFdk : ‖w‖ ≤ ‖F‖ * ‖d k‖ := hw_eq ▸ norm_toEuclideanLin_le F (d k)
        have hadd : ‖w + E‖ ≤ ‖w‖ + ‖E‖ := norm_add_le w E
        linarith
      have hg_pos : 0 < errRecG0 H a b c h₀ (k + 1) :=
        zero_lt_one.trans_le (one_le_errRecG0 H a b c h₀ (k + 1))
      have hsum_step : ∑ j ∈ Finset.range (k + 1),
          (errRecG0 H a b c h₀ (k + 1) / errRecG0 H a b c h₀ (j + 1)) *
            (|a (j + 1)| * h₁ (j + 1)) =
          ‖F‖ * ∑ j ∈ Finset.range k,
              (errRecG0 H a b c h₀ k / errRecG0 H a b c h₀ (j + 1)) *
                (|a (j + 1)| * h₁ (j + 1)) +
            |a (k + 1)| * h₁ (k + 1) := by
        rw [Finset.sum_range_succ, div_self hg_pos.ne', one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [errRecG0_succ]
        change (‖F‖ * errRecG0 H a b c h₀ k / errRecG0 H a b c h₀ (j + 1)) * _ =
          ‖F‖ * ((errRecG0 H a b c h₀ k / errRecG0 H a b c h₀ (j + 1)) * _)
        ring
      have hFih := mul_le_mul_of_nonneg_left ih (norm_nonneg F)
      calc
        ‖d (k + 1)‖ ≤ ‖F‖ * ‖d k‖ + |a (k + 1)| * h₁ (k + 1) := hd_vec
        _ ≤ ‖F‖ * (errRecG0 H a b c h₀ k * (‖Δ 0‖ + ‖Δ 1‖) +
              ∑ j ∈ Finset.range k,
                (errRecG0 H a b c h₀ k / errRecG0 H a b c h₀ (j + 1)) *
                  (|a (j + 1)| * h₁ (j + 1))) + |a (k + 1)| * h₁ (k + 1) := by linarith
        _ = (‖F‖ * errRecG0 H a b c h₀ k) * (‖Δ 0‖ + ‖Δ 1‖) +
              (‖F‖ * ∑ j ∈ Finset.range k,
                (errRecG0 H a b c h₀ k / errRecG0 H a b c h₀ (j + 1)) *
                  (|a (j + 1)| * h₁ (j + 1)) + |a (k + 1)| * h₁ (k + 1)) := by ring
        _ = errRecG0 H a b c h₀ (k + 1) * (‖Δ 0‖ + ‖Δ 1‖) +
              ∑ j ∈ Finset.range (k + 1),
                (errRecG0 H a b c h₀ (k + 1) / errRecG0 H a b c h₀ (j + 1)) *
                  (|a (j + 1)| * h₁ (j + 1)) := by rw [← errRecG0_succ, hsum_step]
  have h1 : ‖Δ (k + 1)‖ ≤ ‖d k‖ := fst_le_norm_pair_vec (norm_nonneg _)
  have hfactor : errRecG0 H a b c h₀ k * (‖Δ 0‖ + ‖Δ 1‖) +
      ∑ j ∈ Finset.range k,
        (errRecG0 H a b c h₀ k / errRecG0 H a b c h₀ (j + 1)) * (|a (j + 1)| * h₁ (j + 1)) =
      errRecG0 H a b c h₀ k *
        (‖Δ 0‖ + ‖Δ 1‖ +
          ∑ j ∈ Finset.range k, (|a (j + 1)| / errRecG0 H a b c h₀ (j + 1)) * h₁ (j + 1)) := by
    rw [mul_add (errRecG0 H a b c h₀ k) (‖Δ 0‖ + ‖Δ 1‖), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact h1.trans ((hd_bound k).trans_eq hfactor)

/-- Constant inhomogeneous three-term recurrence bound: when `‖e_k‖ ≤ h₀ ‖Δ_k‖ + h₁` with constant
`0 ≤ h₁`, `‖Δ_{k+1}‖ ≤ g_k^0 * (‖Δ_0‖ + ‖Δ_1‖ + g_k^1 * h₁)`. -/
theorem norm_errRec_le_const {H : Matrix (Fin m) (Fin m) 𝕜} {Δ e : ℕ → Matrix (Fin m) (Fin n) 𝕜}
    {a b c : ℕ → ℝ} {h₀ h₁ : ℝ}
    (hrec : ∀ k : ℕ, 1 ≤ k →
      Δ (k + 1) = a k • (H * Δ k) + b k • Δ k + c k • Δ (k - 1) + a k • e k)
    (he : ∀ k : ℕ, 1 ≤ k → ‖e k‖ ≤ h₀ * ‖Δ k‖ + h₁)
    (hh₁ : 0 ≤ h₁) (k : ℕ) :
    ‖Δ (k + 1)‖ ≤ errRecG0 H a b c h₀ k * (‖Δ 0‖ + ‖Δ 1‖ + errRecG1 H a b c h₀ k * h₁) := by
  have h := norm_errRec_le (h₁ := fun _ ↦ h₁) hrec he (fun _ _ ↦ hh₁) k
  rwa [← Finset.sum_mul, ← errRecG1_def] at h

end ErrorRecurrence

end Papers.arxiv_2503_22652
