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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2504_12650.Geometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orthogonality Lyapunov Function and Itô Generator Annihilation on $\mathrm{SO}(n)$

This module develops the smooth Frobenius orthogonality Lyapunov function
$$V(M) = \|M^T M - I_n\|_F^2$$
on $\mathbb{R}^{n \times n}$, its exact first and second Fréchet derivatives, $C^2$ regularity,
Itô generator annihilation for Stratonovich-to-Itô SDEs driven by skew-symmetric vector fields,
continuous linear pullbacks, and topological $\mathrm{SO}(n)$ invariance.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2504_12650.orthLyapMat`: orthogonality defect $V(M) = \|M^T M - I_n\|_F^2$,
  together with `orthLyapMat_nonneg` and `orthLyapMat_eq_zero_iff`.
- `Papers.arxiv_2504_12650.gradOrthLyapMat`,
  `Papers.arxiv_2504_12650.gradOrthLyapDerivCLM`,
  `Papers.arxiv_2504_12650.orthLyapFDerivCLM`,
  `Papers.arxiv_2504_12650.orthLyapFDeriv2CLM`,
  `Papers.arxiv_2504_12650.hasFDerivAt_orthLyapMat`,
  `Papers.arxiv_2504_12650.hasFDerivAt_gradOrthLyapMat`,
  `Papers.arxiv_2504_12650.hasFDerivAt_fderiv_orthLyapMat`,
  `Papers.arxiv_2504_12650.contDiff_orthLyapMat`,
  `Papers.arxiv_2504_12650.fderiv_orthLyapMat_apply`,
  `Papers.arxiv_2504_12650.fderiv2_orthLyapMat_apply`:
  explicit first and second Fréchet derivatives and $C^2$ smoothness of $V$.
- `Papers.arxiv_2504_12650.fderiv_orthLyapMat_mul_skew`,
  `Papers.arxiv_2504_12650.ito_generator_orthLyapMat_eq_zero`:
  exact annihilation of the first-order tangent directional derivative $\mathrm{D}V(M)(M A) = 0$
  and of the full Itô generator
  $\mathrm{D}V(M)(M A_e + \frac{1}{2}\sum_j M A_j^2) +
  \frac{1}{2}\sum_j \mathrm{D}^2 V(M)(M A_j)(M A_j) = 0$ for all $M \in \mathbb{R}^{n \times n}$
  and $A_e, A_j \in \mathfrak{so}(n)$.
- `Papers.arxiv_2504_12650.contDiff_orthLyapMat_comp`,
  `Papers.arxiv_2504_12650.fderiv_orthLyapMat_comp_apply`,
  `Papers.arxiv_2504_12650.fderiv2_orthLyapMat_comp_apply`:
  $C^2$ regularity and chain rules under continuous linear maps $T : E \to_L \mathbb{R}^{n \times
  n}$.
- `Papers.arxiv_2504_12650.specialOrthogonalGroup_of_continuous_orth_eq_one`:
  any continuous path $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}^{n \times n}$ starting in
  $\mathrm{SO}(n)$ and satisfying $\varphi(t)^T \varphi(t) = I_n$ for all $t \ge 0$
  remains in $\mathrm{SO}(n)$ for all $t \ge 0$.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2504_12650

section OrthogonalityLyapunov

/-- Smooth Frobenius orthogonality Lyapunov function $V(M) = \|M^T M - I_n\|_F^2$
on $\mathbb{R}^{n \times n}$. -/
@[expose] def orthLyapMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Mᵀ * M - 1‖ ^ 2

/-- Definitional expansion of `orthLyapMat`. -/
theorem orthLyapMat_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    orthLyapMat M = ‖Mᵀ * M - 1‖ ^ 2 := rfl

/-- Nonnegativity of `orthLyapMat`. -/
theorem orthLyapMat_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ orthLyapMat M :=
  sq_nonneg _

/-- `orthLyapMat M = 0` if and only if $M^T M = I_n$. -/
theorem orthLyapMat_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    orthLyapMat M = 0 ↔ Mᵀ * M = 1 := by
  rw [orthLyapMat_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Frobenius gradient $\nabla V(M) = 4 M (M^T M - I_n)$ of `orthLyapMat`. -/
def gradOrthLyapMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (4 : ℝ) • (M * (Mᵀ * M - 1))

/-- Definitional expansion of `gradOrthLyapMat`. -/
theorem gradOrthLyapMat_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    gradOrthLyapMat M = (4 : ℝ) • (M * (Mᵀ * M - 1)) := by
  unfold gradOrthLyapMat
  rfl

/-- Fréchet derivative of `gradOrthLyapMat` at `M`, mapping
$K \mapsto 4 \big(K(M^T M - I_n) + M(K^T M + M^T K)\big)$. -/
def gradOrthLyapDerivCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun K := (4 : ℝ) • (K * (Mᵀ * M - 1) + M * (Kᵀ * M + Mᵀ * K))
  map_add' K₁ K₂ := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, smul_add]
    abel
  map_smul' c K := by
    simp only [RingHom.id_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, smul_comm c (4 : ℝ)]
  cont := by fun_prop

/-- Evaluation of `gradOrthLyapDerivCLM M` at `K`. -/
@[simp]
theorem gradOrthLyapDerivCLM_apply {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) :
    gradOrthLyapDerivCLM M K =
      (4 : ℝ) • (K * (Mᵀ * M - 1) + M * (Kᵀ * M + Mᵀ * K)) := by
  unfold gradOrthLyapDerivCLM
  rfl

private def transposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := Matrix.transpose
  map_add' := Matrix.transpose_add
  map_smul' c X := by simp [Matrix.transpose_smul]
  cont := by fun_prop

private lemma transposeCLM_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    transposeCLM n X = Xᵀ := rfl

private def entryCLM (n : ℕ) (p q : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) q).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) p)

private lemma entryCLM_apply {n : ℕ} (p q : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    entryCLM n p q X = X p q := rfl

private def traceRightLinearMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) where
  toFun G :=
    { toFun := fun H ↦ (Gᵀ * H).trace
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c H ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]
      cont := by fun_prop }
  map_add' G₁ G₂ := by
    ext H
    simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c G := by
    ext H
    simp [Matrix.transpose_smul, Matrix.trace_smul]

private def traceRightCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) where
  toLinearMap := traceRightLinearMap n
  cont := by
    refine ContinuousLinearMap.continuous_of_continuous_uncurry (traceRightLinearMap n) ?_
    change Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (p.1ᵀ * p.2).trace
    fun_prop

private lemma traceRightCLM_apply {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ) :
    traceRightCLM n G H = (Gᵀ * H).trace := rfl

/-- First Fréchet derivative of `orthLyapMat` at `M` as a continuous linear map
$H \mapsto \mathrm{tr}(\nabla V(M)^T H)$. -/
def orthLyapFDerivCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  traceRightCLM n (gradOrthLyapMat M)

/-- Evaluation of `orthLyapFDerivCLM M` at `H`. -/
@[simp]
theorem orthLyapFDerivCLM_apply {n : ℕ} (M H : Matrix (Fin n) (Fin n) ℝ) :
    orthLyapFDerivCLM M H = ((gradOrthLyapMat M)ᵀ * H).trace := by
  unfold orthLyapFDerivCLM
  exact traceRightCLM_apply (gradOrthLyapMat M) H

/-- Equivalence between `orthLyapFDerivCLM M H` and the Frobenius inner product
`⟪gradOrthLyapMat M, H⟫_ℝ`. -/
theorem orthLyapFDerivCLM_eq_inner {n : ℕ} (M H : Matrix (Fin n) (Fin n) ℝ) :
    orthLyapFDerivCLM M H = ⟪gradOrthLyapMat M, H⟫_ℝ := by
  rw [orthLyapFDerivCLM_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Second Fréchet derivative of `orthLyapMat` at `M` as a continuous linear map
$K \mapsto \big(H \mapsto \mathrm{tr}(\mathrm{D}(\nabla V)(M)(K)^T H)\big)$. -/
def orthLyapFDeriv2CLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) :=
  (traceRightCLM n).comp (gradOrthLyapDerivCLM M)

/-- Evaluation of `orthLyapFDeriv2CLM M` at `(K, H)`. -/
@[simp]
theorem orthLyapFDeriv2CLM_apply {n : ℕ} (M K H : Matrix (Fin n) (Fin n) ℝ) :
    orthLyapFDeriv2CLM M K H = ((gradOrthLyapDerivCLM M K)ᵀ * H).trace := by
  unfold orthLyapFDeriv2CLM
  rw [ContinuousLinearMap.comp_apply, traceRightCLM_apply]

/-- Equivalence between `orthLyapFDeriv2CLM M K H` and the Frobenius inner product
`⟪gradOrthLyapDerivCLM M K, H⟫_ℝ`. -/
theorem orthLyapFDeriv2CLM_eq_inner {n : ℕ} (M K H : Matrix (Fin n) (Fin n) ℝ) :
    orthLyapFDeriv2CLM M K H = ⟪gradOrthLyapDerivCLM M K, H⟫_ℝ := by
  rw [orthLyapFDeriv2CLM_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Entrywise sum-of-squares expansion of `orthLyapMat`. -/
theorem orthLyapMat_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    orthLyapMat M = ∑ p : Fin n, ∑ q : Fin n, ((Mᵀ * M - 1) p q) ^ 2 := by
  rw [orthLyapMat_def, norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [RCLike.re_to_real, sq]

private lemma hasFDerivAt_transpose_mul_self_sub_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ Xᵀ * X - 1)
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Mᵀ).comp
          (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) +
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M).comp
          (transposeCLM n)) M := by
  have hmul : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ Xᵀ * X)
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Mᵀ).comp
          (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) +
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M).comp
          (transposeCLM n)) M :=
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).hasFDerivAt.comp M
      (transposeCLM n).hasFDerivAt).clm_apply (hasFDerivAt_id M)
  exact hmul.sub_const (1 : Matrix (Fin n) (Fin n) ℝ)

private lemma trace_transpose_mul_self_sub_one_symm {n : ℕ}
    (M H : Matrix (Fin n) (Fin n) ℝ) :
    ((Mᵀ * M - 1)ᵀ * (Hᵀ * M)).trace = ((M * (Mᵀ * M - 1))ᵀ * H).trace := by
  have hY : (Mᵀ * M - 1)ᵀ = Mᵀ * M - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  calc
    ((Mᵀ * M - 1)ᵀ * (Hᵀ * M)).trace
      = (((Mᵀ * M - 1)ᵀ * (Hᵀ * M))ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (Mᵀ * H * (Mᵀ * M - 1)).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ((Mᵀ * M - 1) * (Mᵀ * H)).trace := Matrix.trace_mul_comm _ _
    _ = ((M * (Mᵀ * M - 1))ᵀ * H).trace := by
        rw [Matrix.transpose_mul, hY, Matrix.mul_assoc]

/-- First Fréchet derivative of `orthLyapMat` at `M` as `orthLyapFDerivCLM M`. -/
theorem hasFDerivAt_orthLyapMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (orthLyapMat (n := n)) (orthLyapFDerivCLM M) M := by
  let g : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun X ↦ Xᵀ * X - 1
  let dg := (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Mᵀ).comp
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) +
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M).comp
      (transposeCLM n)
  have hg : HasFDerivAt g dg M := hasFDerivAt_transpose_mul_self_sub_one M
  have hentry : ∀ p q : Fin n,
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (g X p q) ^ 2)
        (((2 : ℕ) • (g M p q) ^ (2 - 1)) • ((entryCLM n p q).comp dg)) M := by
    intro p q
    have hcomp : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ g X p q)
        ((entryCLM n p q).comp dg) M :=
      (entryCLM n p q).hasFDerivAt.comp M hg
    exact hcomp.pow 2
  have hsum : HasFDerivAt
      (fun X : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p : Fin n, ∑ q : Fin n, (g X p q) ^ 2)
      (∑ p : Fin n, ∑ q : Fin n,
        (((2 : ℕ) • (g M p q) ^ (2 - 1)) • ((entryCLM n p q).comp dg))) M := by
    refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun p _ ↦ ?_
    exact HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun q _ ↦ hentry p q
  have hfn : (fun X : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p : Fin n, ∑ q : Fin n, (g X p q) ^ 2) =
      orthLyapMat (n := n) := by
    ext X
    exact (orthLyapMat_eq_sum X).symm
  rw [hfn] at hsum
  have heq : orthLyapFDerivCLM M =
      ∑ p : Fin n, ∑ q : Fin n,
        (((2 : ℕ) • (g M p q) ^ (2 - 1)) • ((entryCLM n p q).comp dg)) := by
    ext H
    rw [orthLyapFDerivCLM_apply]
    simp only [sum_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, smul_eq_mul]
    change ((gradOrthLyapMat M)ᵀ * H).trace =
      ∑ p : Fin n, ∑ q : Fin n, 2 * g M p q * (dg H) p q
    have hinner : ∑ p : Fin n, ∑ q : Fin n, 2 * g M p q * (dg H) p q =
        2 * ((g M)ᵀ * dg H).trace := by
      have hmul_sum : ∑ p : Fin n, ∑ q : Fin n, g M p q * (dg H) p q =
          ((g M)ᵀ * dg H).trace := by
        rw [← Matrix.frobenius_real_inner_eq_sum_mul,
          Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [← hmul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hinner]
    have hdg : dg H = Mᵀ * H + Hᵀ * M := rfl
    rw [hdg]
    dsimp only [g]
    rw [Matrix.mul_add, Matrix.trace_add,
      ← Matrix.mul_assoc (Mᵀ * M - 1)ᵀ Mᵀ H,
      ← Matrix.transpose_mul M (Mᵀ * M - 1),
      trace_transpose_mul_self_sub_one_symm M H,
      gradOrthLyapMat_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    ring
  rwa [heq]

/-- Second Fréchet derivative of `orthLyapMat` expressed as the Fréchet derivative of
`gradOrthLyapMat` at `M`. -/
theorem hasFDerivAt_gradOrthLyapMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (gradOrthLyapMat (n := n)) (gradOrthLyapDerivCLM M) M := by
  have hprod : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X * (Xᵀ * X - 1))
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) M).comp
          ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Mᵀ).comp
              (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) +
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M).comp
              (transposeCLM n)) +
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (Mᵀ * M - 1)).comp
          (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))) M :=
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).hasFDerivAt.comp M
      (hasFDerivAt_id M)).clm_apply (hasFDerivAt_transpose_mul_self_sub_one M)
  have hsmul : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (4 : ℝ) • (X * (Xᵀ * X - 1)))
      ((4 : ℝ) •
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) M).comp
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Mᵀ).comp
                (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) +
              ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M).comp
                (transposeCLM n)) +
          ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (Mᵀ * M - 1)).comp
            (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)))) M :=
    hprod.const_smul (4 : ℝ)
  have hfn : (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (4 : ℝ) • (X * (Xᵀ * X - 1))) =
      gradOrthLyapMat (n := n) := by
    ext X i j
    rw [gradOrthLyapMat_def]
  rw [hfn] at hsmul
  have heq : gradOrthLyapDerivCLM M =
      (4 : ℝ) •
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) M).comp
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Mᵀ).comp
                (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) +
              ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M).comp
                (transposeCLM n)) +
          ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (Mᵀ * M - 1)).comp
            (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))) := by
    refine ContinuousLinearMap.ext fun K ↦ ?_
    rw [gradOrthLyapDerivCLM_apply]
    change (4 : ℝ) • (K * (Mᵀ * M - 1) + M * (Kᵀ * M + Mᵀ * K)) =
      (4 : ℝ) • (M * (Mᵀ * K + Kᵀ * M) + K * (Mᵀ * M - 1))
    rw [add_comm (M * (Mᵀ * K + Kᵀ * M)), add_comm (Mᵀ * K)]
  rwa [heq]

/-- `orthLyapMat` is $C^2$-smooth on $\mathbb{R}^{n \times n}$. -/
theorem contDiff_orthLyapMat {n : ℕ} :
    ContDiff ℝ 2 (orthLyapMat (n := n)) := by
  have hinner : ContDiff ℝ 2 (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Mᵀ * M - 1) :=
    ((transposeCLM n).contDiff.mul
      (ContinuousLinearMap.contDiff (ContinuousLinearMap.id ℝ _))).sub contDiff_const
  have hsum : ContDiff ℝ 2 (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ∑ p : Fin n, ∑ q : Fin n, ((Mᵀ * M - 1) p q) ^ 2) := by
    refine ContDiff.sum fun p _ ↦ ?_
    refine ContDiff.sum fun q _ ↦ ?_
    exact ((entryCLM n p q).contDiff.comp hinner).pow 2
  have hfn : (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ∑ p : Fin n, ∑ q : Fin n, ((Mᵀ * M - 1) p q) ^ 2) = orthLyapMat (n := n) := by
    ext M
    exact (orthLyapMat_eq_sum M).symm
  rwa [hfn] at hsum

/-- Explicit formula for the first Fréchet derivative of `orthLyapMat` at `M` along `H`. -/
theorem fderiv_orthLyapMat_apply {n : ℕ} (M H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (orthLyapMat (n := n)) M H = ⟪gradOrthLyapMat M, H⟫_ℝ := by
  rw [(hasFDerivAt_orthLyapMat M).fderiv, orthLyapFDerivCLM_eq_inner]

/-- Fréchet derivative of `fderiv ℝ (orthLyapMat (n := n))` at `M` as `orthLyapFDeriv2CLM M`. -/
theorem hasFDerivAt_fderiv_orthLyapMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fderiv ℝ (orthLyapMat (n := n))) (orthLyapFDeriv2CLM M) M := by
  have hfderiv : fderiv ℝ (orthLyapMat (n := n)) =
      (traceRightCLM n) ∘ gradOrthLyapMat (n := n) := by
    ext X H
    rw [(hasFDerivAt_orthLyapMat X).fderiv, orthLyapFDerivCLM_apply, Function.comp_apply,
      traceRightCLM_apply]
  rw [hfderiv]
  exact (traceRightCLM n).hasFDerivAt.comp M (hasFDerivAt_gradOrthLyapMat M)

/-- Explicit formula for the second Fréchet derivative of `orthLyapMat` at `M` along `(K, H)`. -/
theorem fderiv2_orthLyapMat_apply {n : ℕ} (M K H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ (orthLyapMat (n := n))) M K H = ⟪gradOrthLyapDerivCLM M K, H⟫_ℝ := by
  rw [(hasFDerivAt_fderiv_orthLyapMat M).fderiv, orthLyapFDeriv2CLM_eq_inner]

private lemma trace_symm_mul_skew {n : ℕ} {S A : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (hA : Aᵀ = -A) : (S * A).trace = 0 := by
  have hcyc : (S * A).trace = -(S * A).trace := by
    calc
      (S * A).trace = ((S * A)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Aᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
      _ = ((-A) * S).trace := by rw [hA, hS]
      _ = -(A * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(S * A).trace := by rw [Matrix.trace_mul_comm]
  linarith

/-- First-order tangent annihilation: $\mathrm{D}V(M)(M A) = 0$ for every $M \in \mathbb{R}^{n
\times n}$ and every skew-symmetric matrix $A \in \mathfrak{so}(n)$. -/
theorem fderiv_orthLyapMat_mul_skew {n : ℕ} (M A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ skewSymmSubmodule (Fin n)) :
    fderiv ℝ (orthLyapMat (n := n)) M (M * A) = 0 := by
  rw [fderiv_orthLyapMat_apply, gradOrthLyapMat_def,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  set Y : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M - 1
  have hY : Yᵀ = Y := by
    simp only [Y, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  have hSymm : ((Y * (Mᵀ * M))ᵀ) = Y * (Mᵀ * M) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hY]
    have hMM : Mᵀ * M = Y + 1 := by simp [Y]
    rw [hMM, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_comm]
  have htr : (Y * (Mᵀ * M) * A).trace = 0 :=
    trace_symm_mul_skew hSymm (mem_skewSymmSubmodule_iff.mp hA)
  have hassoc : Yᵀ * Mᵀ * (M * A) = Y * (Mᵀ * M) * A := by
    rw [hY, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M A]
  rw [hassoc, htr, mul_zero]

private lemma gradOrthLyapDerivCLM_mul_skew {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B ∈ skewSymmSubmodule (Fin n)) :
    gradOrthLyapDerivCLM M (M * B) = (4 : ℝ) • (M * ((Mᵀ * M - 1) * B)) := by
  rw [gradOrthLyapDerivCLM_apply]
  congr 1
  have hBT : Bᵀ = -B := mem_skewSymmSubmodule_iff.mp hB
  have hinner : (M * B)ᵀ * M + Mᵀ * (M * B) =
      (Mᵀ * M - 1) * B - B * (Mᵀ * M - 1) := by
    rw [Matrix.transpose_mul, hBT]
    simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [hinner]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

private lemma fderiv_orthLyapMat_mul_sq_add_fderiv2_eq_zero {n : ℕ}
    (M B : Matrix (Fin n) (Fin n) ℝ) (hB : B ∈ skewSymmSubmodule (Fin n)) :
    fderiv ℝ (orthLyapMat (n := n)) M (M * B ^ 2) +
      fderiv ℝ (fderiv ℝ (orthLyapMat (n := n))) M (M * B) (M * B) = 0 := by
  set Y : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M - 1
  have hY : Yᵀ = Y := by
    simp only [Y, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  have hBT : Bᵀ = -B := mem_skewSymmSubmodule_iff.mp hB
  have h1 : fderiv ℝ (orthLyapMat (n := n)) M (M * B ^ 2) =
      (4 : ℝ) * (Y * (Mᵀ * M) * B ^ 2).trace := by
    rw [fderiv_orthLyapMat_apply, gradOrthLyapMat_def,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    change (Yᵀ * Mᵀ * (M * B ^ 2)).trace = (Y * (Mᵀ * M) * B ^ 2).trace
    rw [hY, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M (B ^ 2)]
  have h2 : fderiv ℝ (fderiv ℝ (orthLyapMat (n := n))) M (M * B) (M * B) =
      -((4 : ℝ) * (Y * (Mᵀ * M) * B ^ 2).trace) := by
    rw [fderiv2_orthLyapMat_apply, gradOrthLyapDerivCLM_mul_skew M B hB,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    change (4 : ℝ) * (Bᵀ * Yᵀ * Mᵀ * (M * B)).trace =
      -((4 : ℝ) * (Y * (Mᵀ * M) * B ^ 2).trace)
    rw [hBT, hY, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, mul_neg]
    congr 2
    calc
      (B * Y * Mᵀ * (M * B)).trace
        = (B * (Y * (Mᵀ * M) * B)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Y * (Mᵀ * M) * B) * B).trace := Matrix.trace_mul_comm _ _
      _ = (Y * (Mᵀ * M) * B ^ 2).trace := by
            rw [sq, Matrix.mul_assoc]
  rw [h1, h2, add_neg_cancel]

/-- Exact Itô generator annihilation for `orthLyapMat`:
for every $M \in \mathbb{R}^{n \times n}$ and all skew-symmetric matrices
$A_e, A_1, \dots, A_d \in \mathfrak{so}(n)$,
$$\mathrm{D}V(M)\Big(M A_e + \frac{1}{2}\sum_{j=1}^d M A_j^2\Big) +
  \frac{1}{2}\sum_{j=1}^d \mathrm{D}^2 V(M)(M A_j)(M A_j) = 0.$$ -/
theorem ito_generator_orthLyapMat_eq_zero {n d : ℕ}
    (M Ae : Matrix (Fin n) (Fin n) ℝ) (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (hAe : Ae ∈ skewSymmSubmodule (Fin n))
    (hA : ∀ j, A j ∈ skewSymmSubmodule (Fin n)) :
    fderiv ℝ (orthLyapMat (n := n)) M
        (M * Ae + (1 / 2 : ℝ) • ∑ j : Fin d, M * (A j) ^ 2) +
      (1 / 2 : ℝ) * ∑ j : Fin d,
        fderiv ℝ (fderiv ℝ (orthLyapMat (n := n))) M (M * A j) (M * A j) = 0 := by
  rw [map_add, fderiv_orthLyapMat_mul_skew M Ae hAe, zero_add, map_smul, map_sum,
    smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
  have hsum : ∑ j : Fin d,
      (fderiv ℝ (orthLyapMat (n := n)) M (M * (A j) ^ 2) +
        fderiv ℝ (fderiv ℝ (orthLyapMat (n := n))) M (M * A j) (M * A j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      fderiv_orthLyapMat_mul_sq_add_fderiv2_eq_zero M (A j) (hA j)
  rw [hsum, mul_zero]

/-- Pullback of `orthLyapMat` along any continuous linear map $T : E \to_L \mathbb{R}^{n \times n}$
is $C^2$-smooth. -/
theorem contDiff_orthLyapMat_comp {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 2 (fun x : E ↦ orthLyapMat (T x)) :=
  ContDiff.comp contDiff_orthLyapMat T.contDiff

/-- First Fréchet derivative chain rule for `orthLyapMat ∘ T` along a continuous linear map `T`. -/
theorem fderiv_orthLyapMat_comp_apply {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ) (x h : E) :
    fderiv ℝ (fun y : E ↦ orthLyapMat (T y)) x h =
      fderiv ℝ (orthLyapMat (n := n)) (T x) (T h) := by
  have hd : HasFDerivAt (fun y : E ↦ orthLyapMat (T y))
      ((orthLyapFDerivCLM (T x)).comp T) x :=
    (hasFDerivAt_orthLyapMat (T x)).comp x T.hasFDerivAt
  rw [hd.fderiv, (hasFDerivAt_orthLyapMat (T x)).fderiv, ContinuousLinearMap.comp_apply]

/-- Second Fréchet derivative chain rule for `orthLyapMat ∘ T` along a continuous linear map `T`. -/
theorem fderiv2_orthLyapMat_comp_apply {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ) (x k h : E) :
    fderiv ℝ (fderiv ℝ (fun y : E ↦ orthLyapMat (T y))) x k h =
      fderiv ℝ (fderiv ℝ (orthLyapMat (n := n))) (T x) (T k) (T h) := by
  let P : (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ T
  have hf1 : fderiv ℝ (fun y : E ↦ orthLyapMat (T y)) =
      fun y ↦ P (fderiv ℝ (orthLyapMat (n := n)) (T y)) := by
    ext y v
    exact fderiv_orthLyapMat_comp_apply T y v
  have hcomp : HasFDerivAt (fun y : E ↦ fderiv ℝ (orthLyapMat (n := n)) (T y))
      ((orthLyapFDeriv2CLM (T x)).comp T) x :=
    (hasFDerivAt_fderiv_orthLyapMat (T x)).comp x T.hasFDerivAt
  have hf2 : HasFDerivAt (fderiv ℝ (fun y : E ↦ orthLyapMat (T y)))
      (P.comp ((orthLyapFDeriv2CLM (T x)).comp T)) x := by
    rw [hf1, hasFDerivAt_iff_isLittleOTVS]
    have hcomp_o := hasFDerivAt_iff_isLittleOTVS.mp hcomp
    have hP_eq : ∀ y,
        P (fderiv ℝ (orthLyapMat (n := n)) (T y)) -
          P (fderiv ℝ (orthLyapMat (n := n)) (T x)) -
          (P.comp ((orthLyapFDeriv2CLM (T x)).comp T)) (y - x) =
        P (fderiv ℝ (orthLyapMat (n := n)) (T y) -
          fderiv ℝ (orthLyapMat (n := n)) (T x) -
          ((orthLyapFDeriv2CLM (T x)).comp T) (y - x)) := by
      intro y
      simp only [ContinuousLinearMap.comp_apply, map_sub]
    simp_rw [hP_eq]
    exact P.isBigOTVS_comp.trans_isLittleOTVS hcomp_o
  rw [hf2.fderiv, (hasFDerivAt_fderiv_orthLyapMat (T x)).fderiv]
  simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]

private lemma det_sq_eq_one_of_transpose_mul_self {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ * M = 1) :
    M.det ^ 2 = 1 := by
  calc
    M.det ^ 2 = M.det * M.det := sq M.det
    _ = Mᵀ.det * M.det := by rw [Matrix.det_transpose]
    _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
    _ = (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [hM]
    _ = 1 := Matrix.det_one

/-- Any continuous path $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}^{n \times n}$ starting in
$\mathrm{SO}(n)$ and satisfying $\varphi(t)^T \varphi(t) = I_n$ for all $t \ge 0$ stays in
$\mathrm{SO}(n)$ for all $t \ge 0$. -/
theorem specialOrthogonalGroup_of_continuous_orth_eq_one {n : ℕ}
    {φ : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ} (hcont : Continuous φ)
    (h0 : φ 0 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (horth : ∀ t : ℝ≥0, (φ t)ᵀ * (φ t) = 1) :
    ∀ t : ℝ≥0, φ t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  intro t
  refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (horth t), ?_⟩
  by_contra hdet_ne
  have ht_sq : (φ t).det ^ 2 = 1 := det_sq_eq_one_of_transpose_mul_self (horth t)
  have ht_neg : (φ t).det = -1 := by
    rcases sq_eq_one_iff.mp ht_sq with h1 | h1
    · exact absurd h1 hdet_ne
    · exact h1
  let g : ℝ → ℝ := fun r ↦ (φ (Real.toNNReal r)).det
  have hg_cont : Continuous g :=
    Continuous.matrix_det (hcont.comp continuous_real_toNNReal)
  have hg0 : g 0 = 1 := by
    simp only [g, Real.toNNReal_zero]
    exact h0.2
  have hgt : g (t : ℝ) = -1 := by
    simp only [g, Real.toNNReal_coe]
    exact ht_neg
  have hmem : (0 : ℝ) ∈ Set.Icc (g (t : ℝ)) (g 0) := by
    rw [hgt, hg0]
    norm_num
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc' t.2 hg_cont.continuousOn hmem
  have hr_sq : (φ (Real.toNNReal r)).det ^ 2 = 1 :=
    det_sq_eq_one_of_transpose_mul_self (horth (Real.toNNReal r))
  change (φ (Real.toNNReal r)).det = 0 at hr
  rw [hr] at hr_sq
  norm_num at hr_sq

end OrthogonalityLyapunov

end Papers.arxiv_2504_12650
