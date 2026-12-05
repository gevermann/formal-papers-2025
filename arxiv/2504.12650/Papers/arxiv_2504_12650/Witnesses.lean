module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2504_12650.Geometry
public import Papers.arxiv_2504_12650.Scheme

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate $\mathrm{SO}(3)$ Examples and Canonical 3D Wiener Hypotheses

This module constructs concrete non-degenerate $\mathrm{SO}(3)$ ($n = 3, d = 3$) SDE
coefficient pairs for the two numerical examples in Section V of Xi Wang and Victor Solo,
*Tangent Space Parametrization for Stochastic Differential Equations on SO(n)*
(`arXiv:2504.12650v1`), together with the canonical 3D product Wiener space hypotheses:

1. **Canonical $\mathfrak{so}(3)$ basis (`so3SkewBasis`)**:
   $D_{01}, D_{02}, D_{12} \in \mathfrak{so}(3)$ with Frobenius norm $\sqrt{2}$ and Casimir sum
   $\sum_{j=0}^2 D_j^2 = -2 I_3$.
2. **Example 1: Brownian motion on $\mathrm{SO}(3)$ (Section V-A, `eq:son_bm`)**:
   `brownianSO3Drift` ($B_{o,I}(R) = -\frac{1}{2} I_3$) and `brownianSO3Diff`
   ($B_j(R) = \frac{1}{\sqrt{2}} D_j$), verified to be non-zero, measurable, skew-tangent
   (`IsSkewTangentCoeff`), $0$-Lipschitz (`IsFrobeniusLipschitzCoeff`), and $1$-bounded
   (`IsFrobeniusBoundedCoeff`).
3. **Example 2: State-dependent noise on $\mathrm{SO}(3)$ (Section V-B, `eq:sgd-s`)**:
   `stateDepSO3Drift` and `stateDepSO3Diff` with non-constant state-dependent amplitude
   $\tau(R) = \frac{1}{2} - \frac{1}{6}\mathrm{tr}(R)$, verified to be measurable, skew-tangent
   (`IsSkewTangentCoeff`), $4$-bounded (`IsFrobeniusBoundedCoeff`), and $6$-Lipschitz
   (`IsFrobeniusLipschitzCoeff`).
4. **Canonical 3D Wiener space hypotheses**:
   `stronglyMeasurable_multiWienerCoord3`, `isFilteredIndepPreBrownian_multiWienerCoord3`, and
   `continuous_multiWienerCoord3` on `MultiWienerSpace (Fin 3)`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section SkewBasis3

/-- Canonical basis of $\mathfrak{so}(3)$ consisting of $D_{01}, D_{02}, D_{12}$. -/
def so3SkewBasis : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![skewBasisElem 0 1, skewBasisElem 0 2, skewBasisElem 1 2]

/-- Definitional expansion of `so3SkewBasis`. -/
theorem so3SkewBasis_def :
    so3SkewBasis = ![skewBasisElem 0 1, skewBasisElem 0 2, skewBasisElem 1 2] := by
  unfold so3SkewBasis; rfl

/-- Pointwise evaluation of `so3SkewBasis`. -/
@[simp]
theorem so3SkewBasis_apply (j : Fin 3) :
    so3SkewBasis j = ![skewBasisElem 0 1, skewBasisElem 0 2, skewBasisElem 1 2] j := by
  unfold so3SkewBasis; rfl

/-- Each basis element `so3SkewBasis j` belongs to $\mathfrak{so}(3)$. -/
theorem so3SkewBasis_mem_skewSymmSubmodule (j : Fin 3) :
    so3SkewBasis j ∈ skewSymmSubmodule (Fin 3) := by
  fin_cases j
  · exact skewBasisElem_mem_skewSymmSubmodule 0 1
  · exact skewBasisElem_mem_skewSymmSubmodule 0 2
  · exact skewBasisElem_mem_skewSymmSubmodule 1 2

/-- Each basis element `so3SkewBasis j` has Frobenius norm $\sqrt{2}$. -/
theorem frobenius_norm_so3SkewBasis (j : Fin 3) :
    ‖so3SkewBasis j‖ = Real.sqrt 2 := by
  have hsq : ∀ {r s : Fin 3}, r < s → ‖skewBasisElem r s‖ = Real.sqrt 2 := by
    intro r s hrs
    have hnorm_sq : ‖skewBasisElem r s‖ ^ 2 = 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, trace_transpose_skewBasisElem_mul hrs hrs]
      simp
    rw [← Real.sqrt_sq (norm_nonneg (skewBasisElem r s)), hnorm_sq]
  fin_cases j
  · exact hsq (by decide)
  · exact hsq (by decide)
  · exact hsq (by decide)

/-- Casimir identity on $\mathfrak{so}(3)$:
$\sum_{j=0}^2 (\mathrm{so3SkewBasis}\, j)^2 = -2 I_3$. -/
theorem sum_so3SkewBasis_sq :
    ∑ j : Fin 3, so3SkewBasis j ^ 2 = -((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have h0 : so3SkewBasis 0 = skewBasisElem 0 1 := by unfold so3SkewBasis; rfl
  have h1 : so3SkewBasis 1 = skewBasisElem 0 2 := by unfold so3SkewBasis; rfl
  have h2 : so3SkewBasis 2 = skewBasisElem 1 2 := by unfold so3SkewBasis; rfl
  rw [Fin.sum_univ_three, h0, h1, h2, skewBasisElem_sq_of_ne (by decide),
    skewBasisElem_sq_of_ne (by decide), skewBasisElem_sq_of_ne (by decide)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

end SkewBasis3

section BrownianSO3

/-- Itô drift coefficient $B_{o,I}(R) = -\frac{1}{2} I_3$ for Brownian motion on $\mathrm{SO}(3)$
(Section V-A, `eq:son_bm`). -/
def brownianSO3Drift : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ ↦ -((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- Definitional expansion of `brownianSO3Drift`. -/
theorem brownianSO3Drift_def :
    brownianSO3Drift = fun _ ↦ -((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  unfold brownianSO3Drift; rfl

/-- Pointwise evaluation of `brownianSO3Drift`. -/
@[simp]
theorem brownianSO3Drift_apply (R : Matrix (Fin 3) (Fin 3) ℝ) :
    brownianSO3Drift R = -((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  unfold brownianSO3Drift; rfl

/-- Diffusion coefficients $B_j(R) = \frac{1}{\sqrt{2}} D_j$ ($j \in \mathrm{Fin}\,3$) for
Brownian motion on $\mathrm{SO}(3)$ (Section V-A, `eq:son_bm`). -/
def brownianSO3Diff : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun j _ ↦ ((Real.sqrt 2)⁻¹ : ℝ) • so3SkewBasis j

/-- Definitional expansion of `brownianSO3Diff`. -/
theorem brownianSO3Diff_def :
    brownianSO3Diff = fun j _ ↦ ((Real.sqrt 2)⁻¹ : ℝ) • so3SkewBasis j := by
  unfold brownianSO3Diff; rfl

/-- Pointwise evaluation of `brownianSO3Diff`. -/
@[simp]
theorem brownianSO3Diff_apply (j : Fin 3) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    brownianSO3Diff j R = ((Real.sqrt 2)⁻¹ : ℝ) • so3SkewBasis j := by
  unfold brownianSO3Diff; rfl

/-- `brownianSO3Drift` is non-zero. -/
theorem brownianSO3Drift_ne_zero : brownianSO3Drift ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun (congrFun h 1) 0) 0
  simp only [brownianSO3Drift_apply, Pi.zero_apply, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- `brownianSO3Diff` is non-zero. -/
theorem brownianSO3Diff_ne_zero : brownianSO3Diff ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun (congrFun (congrFun h 0) 1) 0) 1
  simp only [brownianSO3Diff_apply, so3SkewBasis_apply, Matrix.cons_val_zero,
    skewBasisElem_apply, Pi.zero_apply, Matrix.zero_apply, Matrix.smul_apply,
    smul_eq_mul] at h01
  norm_num at h01

/-- `brownianSO3Drift` is Borel measurable. -/
theorem measurable_brownianSO3Drift : Measurable brownianSO3Drift := by
  rw [brownianSO3Drift_def]; exact measurable_const

/-- Each `brownianSO3Diff j` is Borel measurable. -/
theorem measurable_brownianSO3Diff (j : Fin 3) : Measurable (brownianSO3Diff j) := by
  have h : brownianSO3Diff j = fun _ ↦ ((Real.sqrt 2)⁻¹ : ℝ) • so3SkewBasis j := by
    unfold brownianSO3Diff; rfl
  rw [h]; exact measurable_const

/-- `brownianSO3Drift` and `brownianSO3Diff` satisfy `IsSkewTangentCoeff`. -/
theorem isSkewTangentCoeff_brownianSO3 :
    IsSkewTangentCoeff brownianSO3Drift brownianSO3Diff := by
  intro R
  refine ⟨?_, fun j ↦ ?_⟩
  · have hBe :
        effectiveTangentDrift brownianSO3Drift brownianSO3Diff (R : Matrix (Fin 3) (Fin 3) ℝ) =
        brownianSO3Drift R - (1 / 2 : ℝ) • ∑ j : Fin 3, (brownianSO3Diff j R) ^ 2 := rfl
    have hsq : ∑ j : Fin 3, (brownianSO3Diff j (R : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 =
        (1 / 2 : ℝ) • ∑ j : Fin 3, so3SkewBasis j ^ 2 := by
      have hterm : ∀ j : Fin 3, (brownianSO3Diff j (R : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 =
          (1 / 2 : ℝ) • so3SkewBasis j ^ 2 := fun j ↦ by
        rw [brownianSO3Diff_apply, smul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      simp_rw [hterm, ← Finset.smul_sum]
    rw [hBe, brownianSO3Drift_apply, hsq, sum_so3SkewBasis_sq, smul_neg, smul_neg, smul_smul,
      smul_smul]
    norm_num
  · rw [brownianSO3Diff_apply]
    exact Submodule.smul_mem _ _ (so3SkewBasis_mem_skewSymmSubmodule j)

/-- `brownianSO3Drift` and `brownianSO3Diff` are $0$-Lipschitz on $\mathrm{SO}(3)$. -/
theorem isFrobeniusLipschitzCoeff_brownianSO3 :
    IsFrobeniusLipschitzCoeff brownianSO3Drift brownianSO3Diff 0 := by
  refine ⟨le_rfl, fun R R' ↦ ?_, fun j R R' ↦ ?_⟩ <;> simp

/-- `brownianSO3Drift` and `brownianSO3Diff` are uniformly bounded by $1$ on $\mathrm{SO}(3)$. -/
theorem isFrobeniusBoundedCoeff_brownianSO3 :
    IsFrobeniusBoundedCoeff brownianSO3Drift brownianSO3Diff 1 := by
  refine ⟨zero_le_one, fun R ↦ ?_, fun j R ↦ ?_⟩
  · have h1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = Real.sqrt 3 :=
      frobenius_norm_specialOrthogonalGroup (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    rw [brownianSO3Drift_apply, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), h1]
    have hsqrt3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
    linarith
  · rw [brownianSO3Diff_apply, norm_smul, Real.norm_of_nonneg (by positivity),
      frobenius_norm_so3SkewBasis, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

end BrownianSO3

section StateDepSO3

/-- State-dependent diffusion coefficients $B_j(R) = \tau(R) D_j$ ($j \in \mathrm{Fin}\,3$) on
$\mathrm{SO}(3)$ (Section V-B, `eq:sgd-s`). -/
def stateDepSO3Diff : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun j R ↦ stateDepNoiseScale R • so3SkewBasis j

/-- Definitional expansion of `stateDepSO3Diff`. -/
theorem stateDepSO3Diff_def :
    stateDepSO3Diff = fun j R ↦ stateDepNoiseScale R • so3SkewBasis j := by
  unfold stateDepSO3Diff; rfl

/-- Pointwise evaluation of `stateDepSO3Diff`. -/
@[simp]
theorem stateDepSO3Diff_apply (j : Fin 3) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    stateDepSO3Diff j R = stateDepNoiseScale R • so3SkewBasis j := by
  unfold stateDepSO3Diff; rfl

/-- State-dependent Itô drift coefficient on $\mathrm{SO}(3)$ (Section V-B, `eq:sgd-s`,
without potential term $B_{o,S} = 0$):
$B_{o,I}(R) = \frac{\tau(R)}{12}(R - R^T) - \tau(R)^2 I_3$. -/
def stateDepSO3Drift : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun R ↦ (stateDepNoiseScale R / (4 * (3 : ℝ))) • (R - Rᵀ) -
    ((stateDepNoiseScale R) ^ 2 * ((3 - 1 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional expansion of `stateDepSO3Drift`. -/
theorem stateDepSO3Drift_def :
    stateDepSO3Drift = fun R ↦ (stateDepNoiseScale R / (4 * (3 : ℝ))) • (R - Rᵀ) -
      ((stateDepNoiseScale R) ^ 2 * ((3 - 1 : ℕ) : ℝ) / 2) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold stateDepSO3Drift; rfl

/-- Pointwise evaluation of `stateDepSO3Drift`. -/
@[simp]
theorem stateDepSO3Drift_apply (R : Matrix (Fin 3) (Fin 3) ℝ) :
    stateDepSO3Drift R = (stateDepNoiseScale R / (4 * (3 : ℝ))) • (R - Rᵀ) -
      ((stateDepNoiseScale R) ^ 2 * ((3 - 1 : ℕ) : ℝ) / 2) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold stateDepSO3Drift; rfl

private lemma continuous_stateDepNoiseScale3 :
    Continuous (stateDepNoiseScale (n := 3)) := by
  have htr : Continuous (fun R : Matrix (Fin 3) (Fin 3) ℝ ↦ R.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    fun_prop
  have hfun : stateDepNoiseScale (n := 3) =
      fun R ↦ (1 / 2 : ℝ) - (1 / (2 * (3 : ℝ))) * R.trace := by
    ext R; rw [stateDepNoiseScale_def]; norm_num
  rw [hfun]
  exact continuous_const.sub (continuous_const.mul htr)

private lemma continuous_transpose_mat3 :
    Continuous (fun R : Matrix (Fin 3) (Fin 3) ℝ ↦ Rᵀ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

/-- `stateDepSO3Drift` is Borel measurable. -/
theorem measurable_stateDepSO3Drift : Measurable stateDepSO3Drift := by
  have hcont : Continuous stateDepSO3Drift := by
    rw [stateDepSO3Drift_def]
    exact ((continuous_stateDepNoiseScale3.div_const _).smul
      (continuous_id.sub continuous_transpose_mat3)).sub
      ((((continuous_stateDepNoiseScale3.pow 2).mul_const _).div_const _).smul continuous_const)
  exact hcont.measurable

/-- Each `stateDepSO3Diff j` is Borel measurable. -/
theorem measurable_stateDepSO3Diff (j : Fin 3) : Measurable (stateDepSO3Diff j) := by
  have hcont : Continuous (stateDepSO3Diff j) := by
    have hfun : stateDepSO3Diff j = fun R ↦ stateDepNoiseScale R • so3SkewBasis j := by
      unfold stateDepSO3Diff; rfl
    rw [hfun]
    exact continuous_stateDepNoiseScale3.smul continuous_const
  exact hcont.measurable

/-- `stateDepSO3Drift` and `stateDepSO3Diff` satisfy `IsSkewTangentCoeff`. -/
theorem isSkewTangentCoeff_stateDepSO3 :
    IsSkewTangentCoeff stateDepSO3Drift stateDepSO3Diff := by
  intro R
  refine ⟨?_, fun j ↦ ?_⟩
  · have hBe :
        effectiveTangentDrift stateDepSO3Drift stateDepSO3Diff (R : Matrix (Fin 3) (Fin 3) ℝ) =
        stateDepSO3Drift R - (1 / 2 : ℝ) • ∑ j : Fin 3, (stateDepSO3Diff j R) ^ 2 := rfl
    have hsum : (1 / 2 : ℝ) • ∑ j : Fin 3,
        (stateDepSO3Diff j (R : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 =
        -(((stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 *
          ((3 - 1 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      have hterm : ∀ j : Fin 3, (stateDepSO3Diff j (R : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 =
          (stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 • so3SkewBasis j ^ 2 := fun j ↦ by
        rw [stateDepSO3Diff_apply, smul_pow]
      simp_rw [hterm]
      rw [← Finset.smul_sum, sum_so3SkewBasis_sq, smul_neg, smul_neg, smul_smul, smul_smul]
      congr 2; norm_num; ring
    rw [hBe, stateDepSO3Drift_apply, hsum, sub_neg_eq_add, sub_add_cancel]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_skewSymmSubmodule_iff, Matrix.transpose_sub, Matrix.transpose_transpose]
    abel
  · rw [stateDepSO3Diff_apply]
    exact Submodule.smul_mem _ _ (so3SkewBasis_mem_skewSymmSubmodule j)

private lemma frobenius_norm_one_mat3 :
    ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = Real.sqrt 3 :=
  frobenius_norm_specialOrthogonalGroup (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)

private lemma frobenius_norm_transpose_mat3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hsq : ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma abs_trace_le_sqrt3_mul_norm (A : Matrix (Fin 3) (Fin 3) ℝ) :
    |A.trace| ≤ Real.sqrt 3 * ‖A‖ := by
  have htr : A.trace = ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), A⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_one, Matrix.one_mul]
  rw [htr, ← frobenius_norm_one_mat3]
  exact abs_real_inner_le_norm (1 : Matrix (Fin 3) (Fin 3) ℝ) A

private lemma abs_stateDepNoiseScale_le_one (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    |stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ)| ≤ 1 := by
  have htr : |(R : Matrix (Fin 3) (Fin 3) ℝ).trace| ≤ 3 := by
    calc
      |(R : Matrix (Fin 3) (Fin 3) ℝ).trace|
        ≤ Real.sqrt 3 * ‖(R : Matrix (Fin 3) (Fin 3) ℝ)‖ := abs_trace_le_sqrt3_mul_norm _
      _ = Real.sqrt 3 * Real.sqrt 3 := by rw [frobenius_norm_specialOrthogonalGroup R]; norm_num
      _ = 3 := Real.mul_self_sqrt (by norm_num)
  rw [stateDepNoiseScale_def]
  have htri := abs_sub (1 / 2 : ℝ)
    ((1 / (2 * ((3 : ℕ) : ℝ))) * (R : Matrix (Fin 3) (Fin 3) ℝ).trace)
  have hmul : |(1 / (2 * ((3 : ℕ) : ℝ))) * (R : Matrix (Fin 3) (Fin 3) ℝ).trace| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    norm_num at htr ⊢; linarith
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
  linarith

/-- `stateDepSO3Drift` and `stateDepSO3Diff` are uniformly bounded by $4$ on $\mathrm{SO}(3)$. -/
theorem isFrobeniusBoundedCoeff_stateDepSO3 :
    IsFrobeniusBoundedCoeff stateDepSO3Drift stateDepSO3Diff 4 := by
  refine ⟨by norm_num, fun R ↦ ?_, fun j R ↦ ?_⟩
  · have hτ := abs_stateDepNoiseScale_le_one R
    have hR : ‖(R : Matrix (Fin 3) (Fin 3) ℝ)‖ = Real.sqrt 3 :=
      frobenius_norm_specialOrthogonalGroup R
    have hsqrt3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
    have hdiff_sub : ‖(R : Matrix (Fin 3) (Fin 3) ℝ) - (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ‖ ≤
        2 * Real.sqrt 3 := by
      have h1 := norm_sub_le (R : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
      rw [frobenius_norm_transpose_mat3, hR] at h1; linarith
    have ht1 : ‖(stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ) / (4 * (3 : ℝ))) •
        ((R : Matrix (Fin 3) (Fin 3) ℝ) - (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4 * 3)]
      have hmul := mul_le_mul (show |stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ)| / (4 * 3) ≤
        1 / 12 by linarith) hdiff_sub (norm_nonneg _) (by norm_num)
      linarith
    have ht2 : ‖((stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 *
        ((3 - 1 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ 2 := by
      have hτ2 : (stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hτ 2
      rw [norm_smul, Real.norm_eq_abs, frobenius_norm_one_mat3,
        show stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 * ((3 - 1 : ℕ) : ℝ) / 2 =
          stateDepNoiseScale (R : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 by norm_num,
        abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul hτ2 hsqrt3 (Real.sqrt_nonneg _) zero_le_one).trans (by norm_num)
    rw [stateDepSO3Drift_apply]
    exact (norm_sub_le _ _).trans (by linarith)
  · have hτ := abs_stateDepNoiseScale_le_one R
    have hsqrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
    rw [stateDepSO3Diff_apply, norm_smul, Real.norm_eq_abs, frobenius_norm_so3SkewBasis]
    exact (mul_le_mul hτ hsqrt2 (Real.sqrt_nonneg _) zero_le_one).trans (by norm_num)

/-- `stateDepSO3Drift` and `stateDepSO3Diff` are $6$-Lipschitz on $\mathrm{SO}(3)$. -/
theorem isFrobeniusLipschitzCoeff_stateDepSO3 :
    IsFrobeniusLipschitzCoeff stateDepSO3Drift stateDepSO3Diff 6 := by
  have hsqrt3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hτ_lip : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      |stateDepNoiseScale A - stateDepNoiseScale B| ≤ (1 / 3 : ℝ) * ‖A - B‖ := by
    intro A B
    rw [stateDepNoiseScale_def, stateDepNoiseScale_def]
    have heq : (1 / 2 : ℝ) - 1 / (2 * ((3 : ℕ) : ℝ)) * A.trace -
        ((1 / 2 : ℝ) - 1 / (2 * ((3 : ℕ) : ℝ)) * B.trace) = -(1 / 6) * (A - B).trace := by
      rw [Matrix.trace_sub]; norm_num; ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    have htr : |(A - B).trace| ≤ 2 * ‖A - B‖ :=
      (abs_trace_le_sqrt3_mul_norm (A - B)).trans
        (mul_le_mul_of_nonneg_right hsqrt3 (norm_nonneg _))
    linarith
  refine ⟨by norm_num, fun R R' ↦ ?_, fun j R R' ↦ ?_⟩
  · let A : Matrix (Fin 3) (Fin 3) ℝ := R
    let B : Matrix (Fin 3) (Fin 3) ℝ := R'
    have hτB := abs_stateDepNoiseScale_le_one R'
    have hτ_sub := hτ_lip A B
    have hA_diff_norm : ‖A - Aᵀ‖ ≤ 4 := by
      have h1 := norm_sub_le A Aᵀ
      rw [frobenius_norm_transpose_mat3, frobenius_norm_specialOrthogonalGroup R] at h1
      norm_num at h1; linarith
    have hAB_diff_norm : ‖(A - B) - (A - B)ᵀ‖ ≤ 2 * ‖A - B‖ := by
      have h1 := norm_sub_le (A - B) (A - B)ᵀ
      rw [frobenius_norm_transpose_mat3] at h1; linarith
    let d₁ (X : Matrix (Fin 3) (Fin 3) ℝ) := (stateDepNoiseScale X / (4 * (3 : ℝ))) • (X - Xᵀ)
    let d₂ (X : Matrix (Fin 3) (Fin 3) ℝ) :=
      ((stateDepNoiseScale X) ^ 2 * ((3 - 1 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hterm1 : ‖d₁ A - d₁ B‖ ≤ ‖A - B‖ := by
      have hsplit : d₁ A - d₁ B = ((stateDepNoiseScale A - stateDepNoiseScale B) / 12) • (A - Aᵀ) +
          (stateDepNoiseScale B / 12) • ((A - B) - (A - B)ᵀ) := by
        ext i j; dsimp only [d₁]; simp [smul_eq_mul]; ring
      rw [hsplit]
      have ha : ‖((stateDepNoiseScale A - stateDepNoiseScale B) / 12) • (A - Aᵀ)‖ ≤
          (1 / 9 : ℝ) * ‖A - B‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        have hmul := mul_le_mul (show |stateDepNoiseScale A - stateDepNoiseScale B| / 12 ≤
          (1 / 36 : ℝ) * ‖A - B‖ by linarith) hA_diff_norm (norm_nonneg _)
          (mul_nonneg (by positivity) (norm_nonneg _))
        linarith
      have hb : ‖(stateDepNoiseScale B / 12) • ((A - B) - (A - B)ᵀ)‖ ≤ (1 / 6 : ℝ) * ‖A - B‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        have hmul := mul_le_mul (show |stateDepNoiseScale B| / 12 ≤ 1 / 12 by linarith)
          hAB_diff_norm (norm_nonneg _) (by norm_num)
        linarith
      exact (norm_add_le _ _).trans (by linarith [norm_nonneg (A - B)])
    have hterm2 : ‖d₂ A - d₂ B‖ ≤ 2 * ‖A - B‖ := by
      have hfactor : d₂ A - d₂ B = ((stateDepNoiseScale A + stateDepNoiseScale B) *
          (stateDepNoiseScale A - stateDepNoiseScale B)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        dsimp only [d₂]; rw [← sub_smul]; congr 1; norm_num; ring
      rw [hfactor, norm_smul, Real.norm_eq_abs, abs_mul, frobenius_norm_one_mat3]
      have hsum_le : |stateDepNoiseScale A + stateDepNoiseScale B| ≤ 2 :=
        (abs_add_le (stateDepNoiseScale A) (stateDepNoiseScale B)).trans
          (by linarith [abs_stateDepNoiseScale_le_one R])
      have hprod := mul_le_mul hsum_le hτ_sub (abs_nonneg _) (by norm_num)
      have hmul := mul_le_mul hprod hsqrt3 (Real.sqrt_nonneg 3) (by positivity)
      linarith [norm_nonneg (A - B)]
    have hsub : stateDepSO3Drift A - stateDepSO3Drift B = (d₁ A - d₁ B) - (d₂ A - d₂ B) := by
      dsimp only [d₁, d₂]; simp only [stateDepSO3Drift_apply]; abel
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith [norm_nonneg (A - B)])
  · rw [stateDepSO3Diff_apply, stateDepSO3Diff_apply, ← sub_smul, norm_smul, Real.norm_eq_abs,
      frobenius_norm_so3SkewBasis]
    have hmul := mul_le_mul (hτ_lip R R') hsqrt2 (Real.sqrt_nonneg 2) (by positivity)
    linarith [norm_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) - R')]

end StateDepSO3

section Wiener3D

/-- Each coordinate Brownian motion `multiWienerCoord (κ := Fin 3) j u` on the canonical 3D
product Wiener space is strongly measurable with respect to the ambient $\sigma$-algebra. -/
theorem stronglyMeasurable_multiWienerCoord3 (j : Fin 3) (u : ℝ≥0) :
    StronglyMeasurable (multiWienerCoord (κ := Fin 3) j u) :=
  ((adapted_multiWienerCoord (κ := Fin 3) j u).mono
    ((multiWienerFiltration (Fin 3)).le u) le_rfl).stronglyMeasurable

/-- The canonical 3D coordinate Brownian motions form an `IsFilteredIndepPreBrownian` family on
`MultiWienerSpace (Fin 3)` relative to `multiWienerFiltration (Fin 3)` and
`multiWienerMeasure (Fin 3)`. -/
theorem isFilteredIndepPreBrownian_multiWienerCoord3 :
    IsFilteredIndepPreBrownian (multiWienerFiltration (Fin 3))
      (multiWienerCoord (κ := Fin 3)) (multiWienerMeasure (Fin 3)) := by
  refine ⟨inferInstance,
    fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    adapted_multiWienerCoord, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  refine indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst) ?_
  let m : MeasurableSpace (MultiWienerSpace (Fin 3)) :=
    ⨆ j : Fin 3, MeasurableSpace.comap
      (multiWienerCoord (κ := Fin 3) j t - multiWienerCoord (κ := Fin 3) j s) inferInstance
  exact (@measurable_pi_iff _ _ _ m _ _).mpr (fun k ↦
    (comap_measurable
      (multiWienerCoord (κ := Fin 3) k t - multiWienerCoord (κ := Fin 3) k s)).mono
      (le_iSup (fun j : Fin 3 ↦ MeasurableSpace.comap
        (multiWienerCoord (κ := Fin 3) j t - multiWienerCoord (κ := Fin 3) j s)
        inferInstance) k) le_rfl) |>.comap_le

/-- Every sample path of each coordinate Brownian motion on `MultiWienerSpace (Fin 3)` is
continuous on $\mathbb{R}_{\ge 0}$. -/
theorem continuous_multiWienerCoord3 (j : Fin 3) (ω : MultiWienerSpace (Fin 3)) :
    Continuous (fun t ↦ multiWienerCoord (κ := Fin 3) j t ω) :=
  continuous_multiWienerCoord j ω

end Wiener3D

end Papers.arxiv_2504_12650
