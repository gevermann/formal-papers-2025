module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul E. Barbone (arXiv metadata: Paul E
   Parbone), Mark Spivack, Orsola Rath Spivack, "Convergence analysis of Left-Right splitting
   surface scattering method", arXiv:2508.12342 (v1), https://arxiv.org/abs/2508.12342v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Left-Right Operator Splitting, Residual Stopping Bounds, and Triangular Discretization

This module formalizes under standard Lean axioms the functional-analytic and matrix-analytic
foundations of the Left-Right (L-R) operator splitting method for rough-surface wave scattering
studied in Paul E. Barbone, Mark Spivack, and Orsola Rath Spivack, *Convergence analysis of
Left-Right splitting surface scattering method* (`arXiv:2508.12342v1`).

Given an invertible left-going surface integral operator $L : E \simeq_L E$ and a bounded
right-going surface integral operator $R : E \to_L E$ on a normed space $E$ over $\mathbb{K}$
(`RCLike`), the governing boundary integral equation $(L + R)\psi = \psi_{\mathrm{inc}}$ is solved
iteratively by the operator Neumann series

$$S_n(\psi_{\mathrm{inc}}) = L^{-1} \sum_{k=0}^n B^k \psi_{\mathrm{inc}}
  = \sum_{k=0}^n (-1)^k L^{-1} (R L^{-1})^k \psi_{\mathrm{inc}}, \qquad B = -R L^{-1}.$$

We establish the algebraic telescoping identities and solution-space similarity between $B$ and
$\widetilde{B} = -L^{-1} R$, Banach-space Neumann series convergence under both $\|B\| < 1$ and
general operator-power decay $B^n \to 0$, two-sided norm equivalence between the observable
incident-data residual $\|(L + R)\psi - \psi_{\mathrm{inc}}\|$ and the true solution error
$\|\psi - (L + R)^{-1}\psi_{\mathrm{inc}}\|$ justifying residual-based semi-convergence stopping,
and the discretized finite-dimensional lower/strictly-upper triangular system over
$\mathrm{EuclideanSpace}\;\mathbb{C}\;(\mathrm{Fin}\;N)$ with forward substitution, sharp
spectral-radius convergence $\rho(-R L^{-1}) < 1$, flat-surface one-step exactness, and concrete
non-self-adjoint convergent and divergent $2 \times 2$ scattering benchmarks.

## Main declarations

- `Papers.arxiv_2508_12342.lrTotalOp`, `Papers.arxiv_2508_12342.lrIterOp`,
  `Papers.arxiv_2508_12342.lrSolIterOp`, `Papers.arxiv_2508_12342.lrPartialSum`:
  Banach/Hilbert L-R total operator $L + R$, data-space iterating operator $B = -R L^{-1}$,
  solution-space iterating operator $\widetilde{B} = -L^{-1} R$, and truncated partial-sum
  operators $S_n = L^{-1} \sum_{k=0}^n B^k$.
- `Papers.arxiv_2508_12342.lrPartialSum_eq_alternating_sum`,
  `Papers.arxiv_2508_12342.lrTotalOp_comp_symm`,
  `Papers.arxiv_2508_12342.lrTotalOp_eq_one_sub_comp`,
  `Papers.arxiv_2508_12342.lrTotalOp_lrPartialSum_sub`,
  `Papers.arxiv_2508_12342.lrPartialSum_eq_sum_lrSolIterOp`:
  alternating expansion, preconditioned factorization, exact telescoping residual
  $(L + R)(S_n v) - v = -B^{n+1} v$, and solution-space similarity.
- `Papers.arxiv_2508_12342.lrTotalEquiv`,
  `Papers.arxiv_2508_12342.summable_lrSeries_of_norm_lt_one`,
  `Papers.arxiv_2508_12342.hasSum_lrSeries_of_norm_lt_one`,
  `Papers.arxiv_2508_12342.tendsto_lrPartialSum_of_norm_lt_one`,
  `Papers.arxiv_2508_12342.norm_lrPartialSum_sub_lrTotalEquiv_symm_le`:
  invertibility of $L + R$ on complete spaces, infinite series representation of $(L + R)^{-1} v$,
  and quantitative geometric truncation error bound.
- `Papers.arxiv_2508_12342.incidentResidual`,
  `Papers.arxiv_2508_12342.incidentResidual_lrPartialSum`,
  `Papers.arxiv_2508_12342.norm_sub_symm_sandwich_incidentResidual`,
  `Papers.arxiv_2508_12342.norm_sub_symm_le_of_incidentResidual_mul_le`,
  `Papers.arxiv_2508_12342.tendsto_symm_iff_tendsto_norm_incidentResidual_zero`:
  incident-field residual $A\psi - \psi_{\mathrm{inc}}$ and residual-error stopping equivalence.
- `Papers.arxiv_2508_12342.IsLowerTriangularMat`,
  `Papers.arxiv_2508_12342.IsStrictUpperTriangularMat`,
  `Papers.arxiv_2508_12342.IsLowerTriangularMat.mulVec_eq_iff_forward_sub`,
  `Papers.arxiv_2508_12342.triangularPrecondEquiv`,
  `Papers.arxiv_2508_12342.forall_tendsto_lrPartialSum_toEuclidean_iff_spectralRadius_lt_one`,
  `Papers.arxiv_2508_12342.contractive_nonSelfAdjoint_benchmark_fin_two`,
  `Papers.arxiv_2508_12342.convergent_nonSelfAdjoint_benchmark_fin_two`,
  `Papers.arxiv_2508_12342.divergent_nonSelfAdjoint_benchmark_fin_two`:
  discretized triangular L-R structure, exact forward substitution, Gauss-Seidel matrix splitting
  identification, necessary and sufficient spectral-radius convergence, and $2 \times 2$
  non-self-adjoint contractive, super-unit-norm convergent, and divergent benchmarks.

## Source correspondence

- `convergence-new.tex`, Section 2:
  - Eq. `(3.2)` (`(L + R) H = H_inc`): `lrTotalOp`, `lrTotalOp_comp_symm`,
    `lrTotalOp_eq_one_sub_comp`, `lrTotalOp_lrPartialSum_sub`.
  - Eqs. `(3.5)`--`(3.6b)` (`H = (L + R)⁻¹ H_inc = L⁻¹ ∑_{n=0}^∞ B^n H_inc`, `B = -R L⁻¹`):
    `lrIterOp`, `lrPartialSum`, `lrPartialSum_eq_alternating_sum`, `lrTotalEquiv`,
    `hasSum_lrSeries_of_norm_lt_one`, `tendsto_lrPartialSum_of_norm_lt_one`,
    `norm_lrPartialSum_sub_lrTotalEquiv_symm_le`.
  - Lines 352--359 and Section 3 (`\label{results}`, lines 394--405, discretized lower-triangular
    $L$ solved by forward substitution $L v = v_{\mathrm{inc}}$ and strictly upper-triangular $R$):
    `IsLowerTriangularMat`, `IsStrictUpperTriangularMat`,
    `IsLowerTriangularMat.mulVec_eq_iff_forward_sub`, `triangularPrecondEquiv`,
    `forall_tendsto_lrPartialSum_toEuclidean_iff_spectralRadius_lt_one`, `lrBenchL`, `lrBenchR`.
- Sections 1 & 6 (lines 222--223, 858--861, 890--892, residual stopping criterion
  `‖A ψ_n - ψ_inc‖` for semi-convergent series): `incidentResidual`,
  `incidentResidual_lrPartialSum`, `norm_sub_symm_sandwich_incidentResidual`,
  `norm_sub_symm_le_of_incidentResidual_mul_le`,
  `tendsto_symm_iff_tendsto_norm_incidentResidual_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Matrix NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2508_12342

/-! ### Banach and Hilbert space Left-Right operator splitting -/

section OperatorSplitting

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Total surface scattering operator $A = L + R$ decomposed into an invertible left-going
component $L$ and a bounded right-going component $R$. -/
def lrTotalOp (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) : E →L[𝕜] E := L.toContinuousLinearMap + R

/-- Definitional formula for `lrTotalOp`. -/
theorem lrTotalOp_def (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    lrTotalOp L R = L.toContinuousLinearMap + R := rfl

/-- Pointwise evaluation of `lrTotalOp`. -/
@[simp, grind =] theorem lrTotalOp_apply (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (v : E) :
    lrTotalOp L R v = L v + R v := rfl

/-- When the right-going operator vanishes ($R = 0$), `lrTotalOp` reduces to $L$. -/
@[simp, grind =] theorem lrTotalOp_zero_right (L : E ≃L[𝕜] E) :
    lrTotalOp L 0 = L.toContinuousLinearMap := by simp [lrTotalOp_def]

/-- Data-space Left-Right iterating operator $B = -R L^{-1}$ acting on incident fields. -/
def lrIterOp (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) : E →L[𝕜] E := -(R.comp L.symm.toContinuousLinearMap)

/-- Definitional formula for `lrIterOp`. -/
theorem lrIterOp_def (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    lrIterOp L R = -(R.comp L.symm.toContinuousLinearMap) := rfl

/-- Pointwise evaluation of `lrIterOp`. -/
@[simp, grind =] theorem lrIterOp_apply (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (v : E) :
    lrIterOp L R v = -R (L.symm v) := rfl

/-- When the right-going operator vanishes ($R = 0$), `lrIterOp` is zero. -/
@[simp, grind =] theorem lrIterOp_zero_right (L : E ≃L[𝕜] E) : lrIterOp L 0 = 0 := by
  simp [lrIterOp_def]

/-- Norm identity `‖lrIterOp L R‖ = ‖R.comp L.symm.toContinuousLinearMap‖`. -/
theorem norm_lrIterOp (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    ‖lrIterOp L R‖ = ‖R.comp L.symm.toContinuousLinearMap‖ := by rw [lrIterOp_def, norm_neg]

/-- Submultiplicative operator-norm bound `‖lrIterOp L R‖ ≤ ‖R‖ * ‖L⁻¹‖`. -/
theorem norm_lrIterOp_le (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    ‖lrIterOp L R‖ ≤ ‖R‖ * ‖L.symm.toContinuousLinearMap‖ := by
  rw [norm_lrIterOp]; exact ContinuousLinearMap.opNorm_comp_le R L.symm.toContinuousLinearMap

/-- Powers of `lrIterOp` alternate in sign: `lrIterOp L R ^ k = (-1) ^ k • (R L⁻¹) ^ k`. -/
theorem lrIterOp_pow_eq_smul (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (k : ℕ) :
    lrIterOp L R ^ k = (-1 : 𝕜) ^ k • (R.comp L.symm.toContinuousLinearMap) ^ k := by
  rw [lrIterOp_def, ← neg_one_smul 𝕜 (R.comp L.symm.toContinuousLinearMap), smul_pow]

/-- Truncated order-$n$ Left-Right operator series $S_n = L^{-1} \sum_{k=0}^n B^k$. -/
def lrPartialSum (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) : E →L[𝕜] E :=
  L.symm.toContinuousLinearMap.comp (∑ k ∈ Finset.range (n + 1), lrIterOp L R ^ k)

/-- Definitional formula for `lrPartialSum`. -/
theorem lrPartialSum_def (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) :
    lrPartialSum L R n =
      L.symm.toContinuousLinearMap.comp (∑ k ∈ Finset.range (n + 1), lrIterOp L R ^ k) := rfl

/-- Leading-order Left-Right approximation $S_0 = L^{-1}$. -/
@[simp, grind =] theorem lrPartialSum_zero (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    lrPartialSum L R 0 = L.symm.toContinuousLinearMap := by
  rw [lrPartialSum_def, Finset.range_one, Finset.sum_singleton, pow_zero]
  exact ContinuousLinearMap.comp_id _

/-- When $R = 0$, every partial sum $S_n$ equals $L^{-1}$. -/
@[simp, grind =] theorem lrPartialSum_zero_right (L : E ≃L[𝕜] E) (n : ℕ) :
    lrPartialSum L 0 n = L.symm.toContinuousLinearMap := by
  rw [lrPartialSum_def, lrIterOp_zero_right, Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_pow_eq, Finset.sum_const,
    nsmul_zero, pow_zero, zero_add]
  exact ContinuousLinearMap.comp_id _

/-- Flat-surface one-step exactness: at $R = 0$, the zeroth partial sum recovers $L^{-1} v$
without higher-order multiple-scattering corrections. -/
theorem lrPartialSum_flat_zero (L : E ≃L[𝕜] E) (vInc : E) : lrPartialSum L 0 0 vInc = L.symm vInc :=
  by simp

/-- Operator step recurrence $S_{n+1} = S_n + L^{-1} B^{n+1}$. -/
theorem lrPartialSum_succ (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) :
    lrPartialSum L R (n + 1) =
      lrPartialSum L R n + L.symm.toContinuousLinearMap.comp (lrIterOp L R ^ (n + 1)) := by
  rw [lrPartialSum_def, Finset.sum_range_succ, ContinuousLinearMap.comp_add, ← lrPartialSum_def]

/-- Pointwise evaluation of `lrPartialSum` as a finite sum of preconditioned iterates. -/
theorem lrPartialSum_apply (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) (v : E) :
    lrPartialSum L R n v = ∑ k ∈ Finset.range (n + 1), L.symm ((lrIterOp L R ^ k) v) := by
  rw [lrPartialSum_def, ContinuousLinearMap.comp_apply, sum_apply, map_sum]; rfl

/-- Pointwise evaluation of `lrPartialSum` pulling $L^{-1}$ outside the finite sum. -/
theorem lrPartialSum_apply_eq_symm_sum (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) (v : E) :
    lrPartialSum L R n v = L.symm (∑ k ∈ Finset.range (n + 1), (lrIterOp L R ^ k) v) := by
  rw [lrPartialSum_def, ContinuousLinearMap.comp_apply, sum_apply]; rfl

/-- Successive partial-sum increment $S_{n+1}(v) - S_n(v) = L^{-1}(B^{n+1} v)$. -/
theorem lrPartialSum_succ_sub (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) (v : E) :
    lrPartialSum L R (n + 1) v - lrPartialSum L R n v = L.symm ((lrIterOp L R ^ (n + 1)) v) := by
  rw [lrPartialSum_succ, add_apply, ContinuousLinearMap.comp_apply, add_sub_cancel_left]; rfl

/-- Alternating multiple-scattering expansion
$S_n(v) = \sum_{k=0}^n (-1)^k L^{-1}((R L^{-1})^k v)$. -/
theorem lrPartialSum_eq_alternating_sum (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) (v : E) :
    lrPartialSum L R n v =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : 𝕜) ^ k • L.symm (((R.comp L.symm.toContinuousLinearMap) ^ k) v) := by
  rw [lrPartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lrIterOp_pow_eq_smul, smul_apply, L.symm.map_smul]

/-- Right-preconditioned factorization $(L + R) L^{-1} = I - B$. -/
theorem lrTotalOp_comp_symm (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    (lrTotalOp L R).comp L.symm.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 E - lrIterOp L R := by
  rw [lrTotalOp_def, ContinuousLinearMap.add_comp, ContinuousLinearEquiv.coe_comp_coe_symm,
    lrIterOp_def, sub_neg_eq_add]

/-- Total operator factorization $L + R = (I - B) L$. -/
theorem lrTotalOp_eq_one_sub_comp (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    lrTotalOp L R =
      (ContinuousLinearMap.id 𝕜 E - lrIterOp L R).comp L.toContinuousLinearMap := by
  rw [← lrTotalOp_comp_symm, ContinuousLinearMap.comp_assoc,
    ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.comp_id]

/-- Operator-level telescoping identity $(L + R) S_n = I - B^{n+1}$. -/
theorem lrTotalOp_comp_lrPartialSum (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) :
    (lrTotalOp L R).comp (lrPartialSum L R n) =
      ContinuousLinearMap.id 𝕜 E - lrIterOp L R ^ (n + 1) := by
  rw [lrPartialSum_def, ← ContinuousLinearMap.comp_assoc, lrTotalOp_comp_symm]
  exact mul_neg_geom_sum (lrIterOp L R) (n + 1)

/-- Exact telescoping partial-sum residual $(L + R)(S_n v) - v = -B^{n+1} v$. -/
theorem lrTotalOp_lrPartialSum_sub (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) (v : E) :
    lrTotalOp L R (lrPartialSum L R n v) - v = -((lrIterOp L R ^ (n + 1)) v) := by
  have h := DFunLike.congr_fun (lrTotalOp_comp_lrPartialSum L R n) v
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at h
  rw [h, sub_sub_cancel_left]

/-- Exact partial-sum error formula $S_n v - A^{-1} v = -A^{-1}(B^{n+1} v)$ whenever an invertible
operator $A : E \simeq_L E$ represents `lrTotalOp L R`. -/
theorem lrPartialSum_sub_symm_of_coe_eq {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) (n : ℕ) (v : E) :
    lrPartialSum L R n v - A.symm v = -A.symm ((lrIterOp L R ^ (n + 1)) v) := by
  apply A.injective
  rw [map_sub, A.apply_symm_apply, map_neg, A.apply_symm_apply]
  change A.toContinuousLinearMap (lrPartialSum L R n v) - v = -((lrIterOp L R ^ (n + 1)) v)
  rw [hA, lrTotalOp_lrPartialSum_sub]

/-- Solution-space Left-Right iterating operator $\widetilde{B} = -L^{-1} R$ conjugate to
`lrIterOp` via $L$. -/
def lrSolIterOp (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) : E →L[𝕜] E :=
  -(L.symm.toContinuousLinearMap.comp R)

/-- Definitional formula for `lrSolIterOp`. -/
theorem lrSolIterOp_def (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    lrSolIterOp L R = -(L.symm.toContinuousLinearMap.comp R) := rfl

/-- Pointwise evaluation of `lrSolIterOp`. -/
@[simp, grind =] theorem lrSolIterOp_apply (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (u : E) :
    lrSolIterOp L R u = -L.symm (R u) := rfl

/-- When $R = 0$, `lrSolIterOp` vanishes. -/
@[simp, grind =] theorem lrSolIterOp_zero_right (L : E ≃L[𝕜] E) : lrSolIterOp L 0 = 0 := by
  simp [lrSolIterOp_def]

/-- Intertwining similarity $L^{-1} B = \widetilde{B} L^{-1}$ between the data-space and
solution-space iterating operators. -/
theorem symm_comp_lrIterOp (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    L.symm.toContinuousLinearMap.comp (lrIterOp L R) =
      (lrSolIterOp L R).comp L.symm.toContinuousLinearMap := by
  rw [lrIterOp_def, lrSolIterOp_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_assoc]

/-- Similarity conjugation $\widetilde{B} = L^{-1} B L$. -/
theorem lrSolIterOp_eq_conj (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) :
    lrSolIterOp L R =
      L.symm.toContinuousLinearMap.comp ((lrIterOp L R).comp L.toContinuousLinearMap) := by
  rw [← ContinuousLinearMap.comp_assoc, symm_comp_lrIterOp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.comp_id]

/-- Power intertwining identity $L^{-1} B^k = \widetilde{B}^k L^{-1}$ for all $k \in \mathbb{N}$. -/
theorem symm_comp_lrIterOp_pow (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (k : ℕ) :
    L.symm.toContinuousLinearMap.comp (lrIterOp L R ^ k) =
      (lrSolIterOp L R ^ k).comp L.symm.toContinuousLinearMap := by
  induction k with
  | zero =>
    change L.symm.toContinuousLinearMap.comp (ContinuousLinearMap.id 𝕜 E) =
      (ContinuousLinearMap.id 𝕜 E).comp L.symm.toContinuousLinearMap
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  | succ k ih =>
    change L.symm.toContinuousLinearMap.comp ((lrIterOp L R ^ k).comp (lrIterOp L R)) =
      ((lrSolIterOp L R ^ k).comp (lrSolIterOp L R)).comp L.symm.toContinuousLinearMap
    rw [← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc, symm_comp_lrIterOp,
      ← ContinuousLinearMap.comp_assoc]

/-- Solution-space representation of the Left-Right partial sum:
$S_n(v) = \sum_{k=0}^n \widetilde{B}^k (L^{-1} v)$. -/
theorem lrPartialSum_eq_sum_lrSolIterOp (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) (v : E) :
    lrPartialSum L R n v = ∑ k ∈ Finset.range (n + 1), (lrSolIterOp L R ^ k) (L.symm v) := by
  rw [lrPartialSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ DFunLike.congr_fun (symm_comp_lrIterOp_pow L R k) v

/-- Stationary fixed-point recurrence $S_{n+1}(v) = \widetilde{B}(S_n(v)) + L^{-1} v$, equivalent
to $L S_{n+1}(v) = -R S_n(v) + v$. -/
theorem lrPartialSum_succ_eq_lrSolIterOp_add (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ) (v : E) :
    lrPartialSum L R (n + 1) v = lrSolIterOp L R (lrPartialSum L R n v) + L.symm v := by
  rw [lrPartialSum_eq_sum_lrSolIterOp, Finset.sum_range_succ', pow_zero, one_apply_eq_self,
    lrPartialSum_eq_sum_lrSolIterOp, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ']; rfl

end OperatorSplitting

/-! ### Neumann and Left-Right operator series convergence -/

section SeriesConvergence

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Given a summable geometric series $\sum_{n=0}^\infty B^n$, `lrTotalOp L R` upgrades to a
continuous linear equivalence whose inverse is $L^{-1} \sum_{n=0}^\infty B^n$. -/
def lrTotalEquivOfSummable (L : E ≃L[𝕜] E) (R : E →L[𝕜] E)
    (hS : Summable fun n : ℕ ↦ lrIterOp L R ^ n) : E ≃L[𝕜] E :=
  ContinuousLinearEquiv.equivOfInverse' (lrTotalOp L R)
    (L.symm.toContinuousLinearMap.comp (∑' n : ℕ, lrIterOp L R ^ n))
    (by
      rw [← ContinuousLinearMap.comp_assoc, lrTotalOp_comp_symm]
      exact hS.one_sub_mul_tsum_pow)
    (by
      have hmul : (∑' n : ℕ, lrIterOp L R ^ n).comp (ContinuousLinearMap.id 𝕜 E - lrIterOp L R) =
          ContinuousLinearMap.id 𝕜 E := hS.tsum_pow_mul_one_sub
      rw [lrTotalOp_eq_one_sub_comp, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc (∑' n : ℕ, lrIterOp L R ^ n), hmul,
        ContinuousLinearMap.id_comp, ContinuousLinearEquiv.coe_symm_comp_coe])

/-- The forward continuous linear map of `lrTotalEquivOfSummable` is `lrTotalOp L R`. -/
@[simp, grind =] theorem toContinuousLinearMap_lrTotalEquivOfSummable (L : E ≃L[𝕜] E)
    (R : E →L[𝕜] E) (hS : Summable fun n : ℕ ↦ lrIterOp L R ^ n) :
    (lrTotalEquivOfSummable L R hS).toContinuousLinearMap = lrTotalOp L R := rfl

/-- Pointwise forward evaluation of `lrTotalEquivOfSummable`. -/
@[simp, grind =] theorem lrTotalEquivOfSummable_apply (L : E ≃L[𝕜] E) (R : E →L[𝕜] E)
    (hS : Summable fun n : ℕ ↦ lrIterOp L R ^ n) (v : E) :
    lrTotalEquivOfSummable L R hS v = lrTotalOp L R v := rfl

/-- Inverse operator formula for `lrTotalEquivOfSummable`. -/
theorem symm_toContinuousLinearMap_lrTotalEquivOfSummable (L : E ≃L[𝕜] E) (R : E →L[𝕜] E)
    (hS : Summable fun n : ℕ ↦ lrIterOp L R ^ n) :
    (lrTotalEquivOfSummable L R hS).symm.toContinuousLinearMap =
      L.symm.toContinuousLinearMap.comp (∑' n : ℕ, lrIterOp L R ^ n) := rfl

/-- Under `Summable (fun n ↦ lrIterOp L R ^ n)`, the Left-Right vector series sums to
`(lrTotalEquivOfSummable L R hS).symm v`. -/
theorem hasSum_lrSeries_of_summable {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hS : Summable fun n : ℕ ↦ lrIterOp L R ^ n) (v : E) :
    HasSum (fun n : ℕ ↦ L.symm ((lrIterOp L R ^ n) v))
      ((lrTotalEquivOfSummable L R hS).symm v) := by
  have heval : HasSum (fun n : ℕ ↦ (lrIterOp L R ^ n) v) ((∑' n : ℕ, lrIterOp L R ^ n) v) :=
    hS.hasSum.map (ContinuousLinearMap.apply 𝕜 E v).toLinearMap.toAddMonoidHom
      (continuous_eval_const v)
  exact heval.map L.symm.toLinearEquiv.toLinearMap.toAddMonoidHom L.symm.continuous

/-- Under `Summable (fun n ↦ lrIterOp L R ^ n)`, the partial sums `lrPartialSum L R n v` converge
to `(lrTotalEquivOfSummable L R hS).symm v`. -/
theorem tendsto_lrPartialSum_of_summable {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hS : Summable fun n : ℕ ↦ lrIterOp L R ^ n) (v : E) :
    Tendsto (fun n : ℕ ↦ lrPartialSum L R n v) atTop
      (𝓝 ((lrTotalEquivOfSummable L R hS).symm v)) :=
  ((tendsto_add_atTop_iff_nat 1).mpr (hasSum_lrSeries_of_summable hS v).tendsto_sum_nat).congr
    fun n ↦ (lrPartialSum_apply L R n v).symm

section CompleteSpace

variable [CompleteSpace E]

/-- In a complete normed operator algebra, operator-power decay $T^n \to 0$ is equivalent to
summability of the Neumann series $\sum_{n=0}^\infty T^n$. -/
theorem summable_pow_iff_tendsto_pow_nhds_zero (T : E →L[𝕜] E) :
    Summable (fun n : ℕ ↦ T ^ n) ↔ Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 0) := by
  refine ⟨Summable.tendsto_atTop_zero, fun hT ↦ ?_⟩
  have hnorm : Tendsto (fun n : ℕ ↦ ‖T ^ n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hT
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hnorm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let m : ℕ := N + 1
  have hm_pos : 0 < m := Nat.succ_pos N
  have hTm : ‖T ^ m‖ ≤ 1 / 2 := (hN m (Nat.le_succ N)).le
  let C : ℝ := ∑ r ∈ Finset.range m, ‖T ^ r‖
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hterm : ∀ q r : ℕ, ‖T ^ (m * q + r)‖ ≤ (1 / 2 : ℝ) ^ q * ‖T ^ r‖ := fun q r ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · rw [pow_add, pow_mul]
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (norm_pow_le' (T ^ m) (Nat.pos_of_ne_zero hq)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hTm q)
  have hgeom : ∀ K : ℕ, ∑ q ∈ Finset.range K, (1 / 2 : ℝ) ^ q ≤ 2 := fun K ↦ by
    have hid := mul_neg_geom_sum (1 / 2 : ℝ) K
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    linarith
  have hsum_le : ∀ K : ℕ, ∑ n ∈ Finset.range K, ‖T ^ n‖ ≤ 2 * C := fun K ↦ by
    let P : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range m
    have hsub : Finset.range K ⊆ P.image (fun p ↦ m * p.1 + p.2) := fun n hn ↦ by
      rw [Finset.mem_range] at hn
      refine Finset.mem_image.mpr ⟨(n / m, n % m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        ((Nat.div_le_self n m).trans_lt hn), Finset.mem_range.mpr (Nat.mod_lt n hm_pos)⟩,
        Nat.div_add_mod n m⟩
    calc
      ∑ n ∈ Finset.range K, ‖T ^ n‖
          ≤ ∑ n ∈ P.image (fun p ↦ m * p.1 + p.2), ‖T ^ n‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ ≤ ∑ p ∈ P, ‖T ^ (m * p.1 + p.2)‖ := Finset.sum_image_le_of_nonneg fun _ _ ↦ norm_nonneg _
      _ = ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range m, ‖T ^ (m * q + r)‖ := Finset.sum_product ..
      _ ≤ ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range m, (1 / 2 : ℝ) ^ q * ‖T ^ r‖ :=
            Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r _ ↦ hterm q r
      _ = (∑ q ∈ Finset.range K, (1 / 2 : ℝ) ^ q) * C := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, C]
      _ ≤ 2 * C := mul_le_mul_of_nonneg_right (hgeom K) hC_nn
  exact (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_le).of_norm

/-- Continuous linear equivalence for `lrTotalOp L R` under operator-power convergence
`Tendsto (fun n ↦ lrIterOp L R ^ n) atTop (𝓝 0)`. -/
def lrTotalEquivOfTendsto (L : E ≃L[𝕜] E) (R : E →L[𝕜] E)
    (hT : Tendsto (fun n : ℕ ↦ lrIterOp L R ^ n) atTop (𝓝 0)) : E ≃L[𝕜] E :=
  lrTotalEquivOfSummable L R ((summable_pow_iff_tendsto_pow_nhds_zero (lrIterOp L R)).mpr hT)

/-- Forward map characterization of `lrTotalEquivOfTendsto`. -/
@[simp, grind =] theorem toContinuousLinearMap_lrTotalEquivOfTendsto (L : E ≃L[𝕜] E)
    (R : E →L[𝕜] E) (hT : Tendsto (fun n : ℕ ↦ lrIterOp L R ^ n) atTop (𝓝 0)) :
    (lrTotalEquivOfTendsto L R hT).toContinuousLinearMap = lrTotalOp L R := rfl

/-- Under `Tendsto (fun n ↦ lrIterOp L R ^ n) atTop (𝓝 0)`, the Left-Right series sums to
`(lrTotalEquivOfTendsto L R hT).symm v`. -/
theorem hasSum_lrSeries_of_tendsto_pow_nhds_zero {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hT : Tendsto (fun n : ℕ ↦ lrIterOp L R ^ n) atTop (𝓝 0)) (v : E) :
    HasSum (fun n : ℕ ↦ L.symm ((lrIterOp L R ^ n) v))
      ((lrTotalEquivOfTendsto L R hT).symm v) :=
  hasSum_lrSeries_of_summable
    ((summable_pow_iff_tendsto_pow_nhds_zero (lrIterOp L R)).mpr hT) v

/-- Under `Tendsto (fun n ↦ lrIterOp L R ^ n) atTop (𝓝 0)`, the partial sums `lrPartialSum L R n v`
converge to `(lrTotalEquivOfTendsto L R hT).symm v`. -/
theorem tendsto_lrPartialSum_of_tendsto_pow_nhds_zero {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hT : Tendsto (fun n : ℕ ↦ lrIterOp L R ^ n) atTop (𝓝 0)) (v : E) :
    Tendsto (fun n : ℕ ↦ lrPartialSum L R n v) atTop
      (𝓝 ((lrTotalEquivOfTendsto L R hT).symm v)) :=
  tendsto_lrPartialSum_of_summable
    ((summable_pow_iff_tendsto_pow_nhds_zero (lrIterOp L R)).mpr hT) v

/-- Under `‖lrIterOp L R‖ < 1`, the operator geometric series $\sum_{n=0}^\infty B^n$ is
summable. -/
theorem summable_pow_lrIterOp_of_norm_lt_one {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hB : ‖lrIterOp L R‖ < 1) : Summable fun n : ℕ ↦ lrIterOp L R ^ n :=
  (summable_pow_iff_tendsto_pow_nhds_zero (lrIterOp L R)).mpr
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hB)

/-- Canonical continuous linear equivalence representing the total scattering operator $L + R$
whenever the Left-Right contraction condition $\|B\| = \|-R L^{-1}\| < 1$ holds. -/
def lrTotalEquiv (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (hB : ‖lrIterOp L R‖ < 1) : E ≃L[𝕜] E :=
  lrTotalEquivOfSummable L R (summable_pow_lrIterOp_of_norm_lt_one hB)

/-- Definitional formula for `lrTotalEquiv`. -/
theorem lrTotalEquiv_def (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (hB : ‖lrIterOp L R‖ < 1) :
    lrTotalEquiv L R hB = lrTotalEquivOfSummable L R (summable_pow_lrIterOp_of_norm_lt_one hB) :=
  rfl

/-- The underlying continuous linear map of `lrTotalEquiv L R hB` is `lrTotalOp L R`. -/
@[simp, grind =] theorem toContinuousLinearMap_lrTotalEquiv (L : E ≃L[𝕜] E) (R : E →L[𝕜] E)
    (hB : ‖lrIterOp L R‖ < 1) :
    (lrTotalEquiv L R hB).toContinuousLinearMap = lrTotalOp L R := rfl

/-- Pointwise forward evaluation of `lrTotalEquiv`. -/
@[simp, grind =] theorem lrTotalEquiv_apply (L : E ≃L[𝕜] E) (R : E →L[𝕜] E)
    (hB : ‖lrIterOp L R‖ < 1) (v : E) : lrTotalEquiv L R hB v = lrTotalOp L R v := rfl

/-- Inverse continuous linear map of `lrTotalEquiv` as the preconditioned Neumann operator series
$L^{-1} \sum_{n=0}^\infty B^n$. -/
theorem symm_toContinuousLinearMap_lrTotalEquiv (L : E ≃L[𝕜] E) (R : E →L[𝕜] E)
    (hB : ‖lrIterOp L R‖ < 1) :
    (lrTotalEquiv L R hB).symm.toContinuousLinearMap =
      L.symm.toContinuousLinearMap.comp (∑' n : ℕ, lrIterOp L R ^ n) := rfl

/-- Under `‖lrIterOp L R‖ < 1`, the Left-Right scattering series $\sum_{n=0}^\infty L^{-1}(B^n v)$
is summable for every incident field $v \in E$. -/
theorem summable_lrSeries_of_norm_lt_one {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hB : ‖lrIterOp L R‖ < 1) (v : E) :
    Summable fun n : ℕ ↦ L.symm ((lrIterOp L R ^ n) v) :=
  (hasSum_lrSeries_of_summable (summable_pow_lrIterOp_of_norm_lt_one hB) v).summable

/-- Exact Left-Right infinite series solution: under `‖lrIterOp L R‖ < 1`,
$\sum_{n=0}^\infty L^{-1}(B^n v) = (L + R)^{-1} v$. -/
theorem hasSum_lrSeries_of_norm_lt_one {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hB : ‖lrIterOp L R‖ < 1) (v : E) :
    HasSum (fun n : ℕ ↦ L.symm ((lrIterOp L R ^ n) v)) ((lrTotalEquiv L R hB).symm v) :=
  hasSum_lrSeries_of_summable (summable_pow_lrIterOp_of_norm_lt_one hB) v

/-- `tsum` form of the Left-Right infinite series solution under `‖lrIterOp L R‖ < 1`. -/
theorem tsum_lrSeries_of_norm_lt_one {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hB : ‖lrIterOp L R‖ < 1) (v : E) :
    (∑' n : ℕ, L.symm ((lrIterOp L R ^ n) v)) = (lrTotalEquiv L R hB).symm v :=
  (hasSum_lrSeries_of_norm_lt_one hB v).tsum_eq

/-- Convergence of the truncated Left-Right partial sums $S_n(v) \to (L + R)^{-1} v$ as
$n \to \infty$ whenever `‖lrIterOp L R‖ < 1`. -/
theorem tendsto_lrPartialSum_of_norm_lt_one {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hB : ‖lrIterOp L R‖ < 1) (v : E) :
    Tendsto (fun n : ℕ ↦ lrPartialSum L R n v) atTop (𝓝 ((lrTotalEquiv L R hB).symm v)) :=
  tendsto_lrPartialSum_of_summable (summable_pow_lrIterOp_of_norm_lt_one hB) v

/-- Operator-norm convergence $S_n \to (L + R)^{-1}$ in $E \to_L E$ under `‖lrIterOp L R‖ < 1`. -/
theorem tendsto_lrPartialSum_op_of_norm_lt_one {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hB : ‖lrIterOp L R‖ < 1) :
    Tendsto (fun n : ℕ ↦ lrPartialSum L R n) atTop
      (𝓝 (lrTotalEquiv L R hB).symm.toContinuousLinearMap) := by
  have hgeom : HasSum (fun k : ℕ ↦ lrIterOp L R ^ k) (∑' k : ℕ, lrIterOp L R ^ k) :=
    (summable_pow_lrIterOp_of_norm_lt_one hB).hasSum
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hgeom.tendsto_sum_nat
  have hcont : Continuous (fun T : E →L[𝕜] E ↦ L.symm.toContinuousLinearMap * T) :=
    continuous_const.mul continuous_id
  rw [symm_toContinuousLinearMap_lrTotalEquiv]
  exact ((hcont.tendsto _).comp hshift).congr fun _ ↦ rfl

/-- Quantitative geometric truncation error bound for the order-$n$ Left-Right approximation:
$\|S_n(v) - (L + R)^{-1} v\| \le \frac{\|L^{-1}\| \|B\|^{n+1}}{1 - \|B\|} \|v\|$. -/
theorem norm_lrPartialSum_sub_lrTotalEquiv_symm_le {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hB : ‖lrIterOp L R‖ < 1) (n : ℕ) (v : E) :
    ‖lrPartialSum L R n v - (lrTotalEquiv L R hB).symm v‖ ≤
      ‖L.symm.toContinuousLinearMap‖ * ‖lrIterOp L R‖ ^ (n + 1) / (1 - ‖lrIterOp L R‖) * ‖v‖ := by
  have htail : HasSum (fun k : ℕ ↦ L.symm ((lrIterOp L R ^ (k + (n + 1))) v))
      ((lrTotalEquiv L R hB).symm v - lrPartialSum L R n v) := by
    rw [lrPartialSum_apply]
    exact (hasSum_nat_add_iff' (n + 1)).mpr (hasSum_lrSeries_of_norm_lt_one hB v)
  let c : ℝ := ‖L.symm.toContinuousLinearMap‖ * ‖lrIterOp L R‖ ^ (n + 1) * ‖v‖
  have hmajor : HasSum (fun k : ℕ ↦ c * ‖lrIterOp L R‖ ^ k) (c * (1 - ‖lrIterOp L R‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hB).mul_left c
  have hterm : ∀ k : ℕ,
      ‖L.symm ((lrIterOp L R ^ (k + (n + 1))) v)‖ ≤ c * ‖lrIterOp L R‖ ^ k := fun k ↦ by
    have hL : ‖L.symm ((lrIterOp L R ^ (k + (n + 1))) v)‖ ≤
        ‖L.symm.toContinuousLinearMap‖ * ‖(lrIterOp L R ^ (k + (n + 1))) v‖ :=
      L.symm.toContinuousLinearMap.le_opNorm _
    have hv : ‖(lrIterOp L R ^ (k + (n + 1))) v‖ ≤ ‖lrIterOp L R ^ (k + (n + 1))‖ * ‖v‖ :=
      (lrIterOp L R ^ (k + (n + 1))).le_opNorm v
    have hp : ‖lrIterOp L R ^ (k + (n + 1))‖ ≤ ‖lrIterOp L R‖ ^ (k + (n + 1)) :=
      norm_pow_le' (lrIterOp L R) (by omega)
    calc
      ‖L.symm ((lrIterOp L R ^ (k + (n + 1))) v)‖
          ≤ ‖L.symm.toContinuousLinearMap‖ * (‖lrIterOp L R ^ (k + (n + 1))‖ * ‖v‖) :=
            hL.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * (‖lrIterOp L R‖ ^ (k + (n + 1)) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
              (norm_nonneg _)
      _ = c * ‖lrIterOp L R‖ ^ k := by dsimp [c]; rw [pow_add]; ring
  rw [norm_sub_rev, ← htail.tsum_eq]
  refine (tsum_of_norm_bounded hmajor hterm).trans_eq ?_
  dsimp [c]; ring

end CompleteSpace

end SeriesConvergence

/-! ### Incident-field residual and semi-convergence stopping-criterion bounds -/

section StoppingCriterion

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Observable incident-data residual $A\psi - \psi_{\mathrm{inc}}$ obtained by substituting an
approximate surface field $\psi$ into the forward scattering operator $A$. -/
def incidentResidual (A : E →L[𝕜] E) (ψ ψInc : E) : E := A ψ - ψInc

/-- Definitional formula for `incidentResidual`. -/
theorem incidentResidual_def (A : E →L[𝕜] E) (ψ ψInc : E) :
    incidentResidual A ψ ψInc = A ψ - ψInc := rfl

/-- Evaluation formula for `incidentResidual`. -/
theorem incidentResidual_apply (A : E →L[𝕜] E) (ψ ψInc : E) :
    incidentResidual A ψ ψInc = A ψ - ψInc := rfl

/-- At zero trial field $\psi = 0$, the incident residual is $-\psi_{\mathrm{inc}}$. -/
@[simp, grind =] theorem incidentResidual_zero (A : E →L[𝕜] E) (ψInc : E) :
    incidentResidual A 0 ψInc = -ψInc := by simp [incidentResidual_def]

/-- At zero incident data $\psi_{\mathrm{inc}} = 0$, the incident residual is $A\psi$. -/
@[simp, grind =] theorem incidentResidual_zero_right (A : E →L[𝕜] E) (ψ : E) :
    incidentResidual A ψ 0 = A ψ := by simp [incidentResidual_def]

/-- The exact solution $A^{-1}\psi_{\mathrm{inc}}$ has zero incident residual. -/
@[simp, grind =] theorem incidentResidual_symm_self (A : E ≃L[𝕜] E) (ψInc : E) :
    incidentResidual A.toContinuousLinearMap (A.symm ψInc) ψInc = 0 := by
  simp [incidentResidual_def]

/-- Exact formula for the incident residual of the $n$-th Left-Right partial sum:
$(L + R)(S_n \psi_{\mathrm{inc}}) - \psi_{\mathrm{inc}} = -B^{n+1} \psi_{\mathrm{inc}}$. -/
@[simp, grind =] theorem incidentResidual_lrPartialSum (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (n : ℕ)
    (ψInc : E) :
    incidentResidual (lrTotalOp L R) (lrPartialSum L R n ψInc) ψInc =
      -((lrIterOp L R ^ (n + 1)) ψInc) := by
  rw [incidentResidual_def, lrTotalOp_lrPartialSum_sub]

/-- Forward error-residual identity $A(\psi - A^{-1}\psi_{\mathrm{inc}}) =
A\psi - \psi_{\mathrm{inc}}$. -/
theorem apply_sub_symm_eq_incidentResidual (A : E ≃L[𝕜] E) (ψ ψInc : E) :
    A (ψ - A.symm ψInc) = incidentResidual A.toContinuousLinearMap ψ ψInc := by
  rw [map_sub, A.apply_symm_apply, incidentResidual_def]; rfl

/-- Inverse error-residual identity $\psi - A^{-1}\psi_{\mathrm{inc}} =
A^{-1}(A\psi - \psi_{\mathrm{inc}})$. -/
theorem sub_symm_eq_symm_incidentResidual (A : E ≃L[𝕜] E) (ψ ψInc : E) :
    ψ - A.symm ψInc = A.symm (incidentResidual A.toContinuousLinearMap ψ ψInc) := by
  rw [← apply_sub_symm_eq_incidentResidual, A.symm_apply_apply]

/-- On a nontrivial normed space, every continuous linear equivalence has strictly positive
operator norm. -/
theorem opNorm_toContinuousLinearMap_pos [Nontrivial E] (A : E ≃L[𝕜] E) :
    0 < ‖A.toContinuousLinearMap‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hAv : 0 < ‖A v‖ := norm_pos_iff.mpr (A.map_eq_zero_iff.not.mpr hv)
  exact pos_of_mul_pos_left (hAv.trans_le (A.toContinuousLinearMap.le_opNorm v)) (norm_nonneg v)

/-- Residual norm bound
$\|A\psi - \psi_{\mathrm{inc}}\| \le \|A\| \|\psi - A^{-1}\psi_{\mathrm{inc}}\|$. -/
theorem norm_incidentResidual_le_mul_norm_sub_symm (A : E ≃L[𝕜] E) (ψ ψInc : E) :
    ‖incidentResidual A.toContinuousLinearMap ψ ψInc‖ ≤
      ‖A.toContinuousLinearMap‖ * ‖ψ - A.symm ψInc‖ := by
  rw [← apply_sub_symm_eq_incidentResidual]
  exact A.toContinuousLinearMap.le_opNorm (ψ - A.symm ψInc)

/-- Lower error bound from the incident residual on a nontrivial space:
$\|A\psi - \psi_{\mathrm{inc}}\| / \|A\| \le \|\psi - A^{-1}\psi_{\mathrm{inc}}\|$. -/
theorem norm_incidentResidual_div_le_norm_sub_symm [Nontrivial E] (A : E ≃L[𝕜] E) (ψ ψInc : E) :
    ‖incidentResidual A.toContinuousLinearMap ψ ψInc‖ / ‖A.toContinuousLinearMap‖ ≤
      ‖ψ - A.symm ψInc‖ := by
  rw [div_le_iff₀ (opNorm_toContinuousLinearMap_pos A), mul_comm]
  exact norm_incidentResidual_le_mul_norm_sub_symm A ψ ψInc

/-- Upper error bound from the incident residual:
$\|\psi - A^{-1}\psi_{\mathrm{inc}}\| \le \|A^{-1}\| \|A\psi - \psi_{\mathrm{inc}}\|$. -/
theorem norm_sub_symm_le_norm_symm_mul_incidentResidual (A : E ≃L[𝕜] E) (ψ ψInc : E) :
    ‖ψ - A.symm ψInc‖ ≤
      ‖A.symm.toContinuousLinearMap‖ * ‖incidentResidual A.toContinuousLinearMap ψ ψInc‖ := by
  rw [sub_symm_eq_symm_incidentResidual]
  exact A.symm.toContinuousLinearMap.le_opNorm _

/-- Two-sided norm sandwich showing that the observable incident residual tracks the unknown
solution error up to the operator condition factors $\|A\|$ and $\|A^{-1}\|$. -/
theorem norm_sub_symm_sandwich_incidentResidual [Nontrivial E] (A : E ≃L[𝕜] E) (ψ ψInc : E) :
    ‖incidentResidual A.toContinuousLinearMap ψ ψInc‖ / ‖A.toContinuousLinearMap‖ ≤
        ‖ψ - A.symm ψInc‖ ∧
      ‖ψ - A.symm ψInc‖ ≤
        ‖A.symm.toContinuousLinearMap‖ * ‖incidentResidual A.toContinuousLinearMap ψ ψInc‖ :=
  ⟨norm_incidentResidual_div_le_norm_sub_symm A ψ ψInc,
    norm_sub_symm_le_norm_symm_mul_incidentResidual A ψ ψInc⟩

/-- Semi-convergence stopping optimality comparison: whenever a candidate iterate $\psi_1$ has
residual norm smaller than $\psi_2$ by at least the condition factor $\|A\| \|A^{-1}\|$, its true
solution error does not exceed that of $\psi_2$. -/
theorem norm_sub_symm_le_of_incidentResidual_mul_le (A : E ≃L[𝕜] E) (ψ₁ ψ₂ ψInc : E)
    (h : ‖incidentResidual A.toContinuousLinearMap ψ₁ ψInc‖ *
        (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) ≤
      ‖incidentResidual A.toContinuousLinearMap ψ₂ ψInc‖) :
    ‖ψ₁ - A.symm ψInc‖ ≤ ‖ψ₂ - A.symm ψInc‖ := by
  nontriviality E
  have hpos : 0 < ‖A.toContinuousLinearMap‖ := opNorm_toContinuousLinearMap_pos A
  have h1 := norm_sub_symm_le_norm_symm_mul_incidentResidual A ψ₁ ψInc
  have h2 := norm_incidentResidual_le_mul_norm_sub_symm A ψ₂ ψInc
  have hmul : ‖A.toContinuousLinearMap‖ * ‖ψ₁ - A.symm ψInc‖ ≤
      ‖A.toContinuousLinearMap‖ * ‖ψ₂ - A.symm ψInc‖ := by
    calc
      ‖A.toContinuousLinearMap‖ * ‖ψ₁ - A.symm ψInc‖
          ≤ ‖A.toContinuousLinearMap‖ *
              (‖A.symm.toContinuousLinearMap‖ *
                ‖incidentResidual A.toContinuousLinearMap ψ₁ ψInc‖) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
      _ = ‖incidentResidual A.toContinuousLinearMap ψ₁ ψInc‖ *
            (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) := by ring
      _ ≤ ‖incidentResidual A.toContinuousLinearMap ψ₂ ψInc‖ := h
      _ ≤ ‖A.toContinuousLinearMap‖ * ‖ψ₂ - A.symm ψInc‖ := h2
  exact le_of_mul_le_mul_left hmul hpos

/-- Convergence of an iterate sequence $\psi_n \to A^{-1}\psi_{\mathrm{inc}}$ is equivalent to
vanishing of the incident residual norm $\|A\psi_n - \psi_{\mathrm{inc}}\| \to 0$. -/
theorem tendsto_symm_iff_tendsto_norm_incidentResidual_zero (A : E ≃L[𝕜] E) (ψSeq : ℕ → E)
    (ψInc : E) :
    Tendsto ψSeq atTop (𝓝 (A.symm ψInc)) ↔
      Tendsto (fun n ↦ ‖incidentResidual A.toContinuousLinearMap (ψSeq n) ψInc‖) atTop (𝓝 0) := by
  rw [← tendsto_sub_nhds_zero_iff, ← tendsto_zero_iff_norm_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, map_zero, apply_sub_symm_eq_incidentResidual] using
      (A.continuous.tendsto 0).comp h
  · simpa only [Function.comp_def, map_zero, ← sub_symm_eq_symm_incidentResidual] using
      (A.symm.continuous.tendsto 0).comp h

end StoppingCriterion

/-! ### Discretized finite-dimensional triangular Left-Right system -/

section DiscretizedTriangular

section MatrixPredicates

variable {N : ℕ} {𝕜 : Type*}

/-- Lower-triangularity predicate on `N × N` discretized scattering matrices ($L_{ij} = 0$ for
$i < j$), modeling causal left-to-right range discretization. -/
def IsLowerTriangularMat [Zero 𝕜] (L : Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  ∀ i j : Fin N, i < j → L i j = 0

/-- Definitional unfolding of `IsLowerTriangularMat`. -/
theorem isLowerTriangularMat_def [Zero 𝕜] (L : Matrix (Fin N) (Fin N) 𝕜) :
    IsLowerTriangularMat L ↔ ∀ i j : Fin N, i < j → L i j = 0 := Iff.rfl

/-- Simplification characterization of `IsLowerTriangularMat`. -/
@[simp, grind =] theorem isLowerTriangularMat_iff [Zero 𝕜] {L : Matrix (Fin N) (Fin N) 𝕜} :
    IsLowerTriangularMat L ↔ ∀ i j : Fin N, i < j → L i j = 0 := Iff.rfl

/-- `IsLowerTriangularMat L` coincides with `L.BlockTriangular OrderDual.toDual`
(`Matrix.IsLowerTriangular`). -/
theorem IsLowerTriangularMat.blockTriangular [Zero 𝕜] {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) : L.BlockTriangular OrderDual.toDual :=
  fun i j hij ↦ hL i j hij

/-- Strict upper-triangularity predicate on `N × N` discretized right-going scattering matrices
($R_{ij} = 0$ for $j \le i$, so the diagonal and lower triangle vanish). -/
def IsStrictUpperTriangularMat [Zero 𝕜] (R : Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  ∀ i j : Fin N, j ≤ i → R i j = 0

/-- Definitional unfolding of `IsStrictUpperTriangularMat`. -/
theorem isStrictUpperTriangularMat_def [Zero 𝕜] (R : Matrix (Fin N) (Fin N) 𝕜) :
    IsStrictUpperTriangularMat R ↔ ∀ i j : Fin N, j ≤ i → R i j = 0 := Iff.rfl

/-- Simplification characterization of `IsStrictUpperTriangularMat`. -/
@[simp, grind =] theorem isStrictUpperTriangularMat_iff [Zero 𝕜] {R : Matrix (Fin N) (Fin N) 𝕜} :
    IsStrictUpperTriangularMat R ↔ ∀ i j : Fin N, j ≤ i → R i j = 0 := Iff.rfl

/-- Every diagonal entry of a strictly upper-triangular matrix vanishes. -/
theorem IsStrictUpperTriangularMat.diag_eq_zero [Zero 𝕜] {R : Matrix (Fin N) (Fin N) 𝕜}
    (hR : IsStrictUpperTriangularMat R) (i : Fin N) : R i i = 0 := hR i i le_rfl

/-- Every strictly upper-triangular matrix is upper triangular (`Matrix.IsUpperTriangular`). -/
theorem IsStrictUpperTriangularMat.isUpperTriangular [Zero 𝕜] {R : Matrix (Fin N) (Fin N) 𝕜}
    (hR : IsStrictUpperTriangularMat R) : R.IsUpperTriangular := fun i j hji ↦ hR i j hji.le

/-- Every strictly upper-triangular matrix is nilpotent (`R ^ N = 0`). -/
theorem IsStrictUpperTriangularMat.isNilpotent [Semiring 𝕜] {R : Matrix (Fin N) (Fin N) 𝕜}
    (hR : IsStrictUpperTriangularMat R) : _root_.IsNilpotent R :=
  Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero hR.isUpperTriangular hR.diag_eq_zero

/-- The determinant of a lower-triangular matrix is the product of its diagonal entries. -/
theorem IsLowerTriangularMat.det_eq_prod_diag [CommRing 𝕜] {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) : L.det = ∏ i : Fin N, L i i :=
  Matrix.det_of_isLowerTriangular L hL.blockTriangular

/-- Over a field, a lower-triangular matrix is invertible if and only if every diagonal entry is
nonzero. -/
theorem IsLowerTriangularMat.isUnit_iff_forall_diag_ne_zero [Field 𝕜]
    {L : Matrix (Fin N) (Fin N) 𝕜} (hL : IsLowerTriangularMat L) :
    IsUnit L ↔ ∀ i : Fin N, L i i ≠ 0 := by
  rw [L.isUnit_iff_isUnit_det, hL.det_eq_prod_diag, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

/-- Nonsingular inversion preserves lower triangularity. -/
theorem IsLowerTriangularMat.inv [CommRing 𝕜] {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) : IsLowerTriangularMat L⁻¹ := by
  by_cases hdet : IsUnit L.det
  · let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
    exact fun i j hij ↦ Matrix.blockTriangular_inv_of_blockTriangular hL.blockTriangular hij
  · rw [Matrix.nonsing_inv_apply_not_isUnit L hdet]
    exact fun _ _ _ ↦ rfl

/-- Row-wise expansion of $L v$ for a lower-triangular matrix $L$: only indices $j \le i$
contribute. -/
theorem IsLowerTriangularMat.mulVec_apply [CommRing 𝕜] {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (v : Fin N → 𝕜) (i : Fin N) :
    (L *ᵥ v) i = L i i * v i + ∑ j ∈ Finset.univ.filter (· < i), L i j * v j := by
  rw [Matrix.mulVec, dotProduct]
  have hvanish : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      j ∉ insert i (Finset.univ.filter (· < i)) → L i j * v j = 0 := fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    rw [hL i j (lt_of_le_of_ne (not_lt.mp hj.2) (Ne.symm hj.1)), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) hvanish, Finset.sum_insert (by simp)]

/-- Exact forward-substitution characterization of the lower-triangular linear system
$L v = v_{\mathrm{inc}}$ when every diagonal entry $L_{ii}$ is nonzero:
$v_i = L_{ii}^{-1} \bigl(v_{\mathrm{inc}, i} - \sum_{j < i} L_{ij} v_j\bigr)$. -/
theorem IsLowerTriangularMat.mulVec_eq_iff_forward_sub [Field 𝕜] {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0) (v vInc : Fin N → 𝕜) :
    L *ᵥ v = vInc ↔
      ∀ i : Fin N, v i = (L i i)⁻¹ * (vInc i - ∑ j ∈ Finset.univ.filter (· < i), L i j * v j) := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hL.mulVec_apply v i]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← eq_sub_of_add_eq h, inv_mul_cancel_left₀ (hdiag i)]
  · rw [h, mul_inv_cancel_left₀ (hdiag i), sub_add_cancel]

/-- Matrix splitting certificate: for lower-triangular $L$ with nonzero diagonal and any $R$,
$(L, -R)$ is a nonsingular matrix splitting of $L + R$. -/
theorem IsLowerTriangularMat.isMatrixSplitting_add [Field 𝕜] {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (R : Matrix (Fin N) (Fin N) 𝕜) :
    (L + R).IsMatrixSplitting L (-R) :=
  Matrix.isMatrixSplitting_iff.mpr
    ⟨hL.isUnit_iff_forall_diag_ne_zero.mpr hdiag, (sub_neg_eq_add L R).symm⟩

/-- When $L$ is lower triangular and $R$ is strictly upper triangular, the Left-Right decomposition
$A = L + R$ recovers the exact Gauss-Seidel components $L = D - L_{\mathrm{strict}}$ and
$-R = U_{\mathrm{strict}}$ of $A$, with `gaussSeidelMatrix` equal to $-L^{-1} R$. -/
theorem IsLowerTriangularMat.gaussSeidel_parts_add [CommRing 𝕜]
    {L R : Matrix (Fin N) (Fin N) 𝕜} (hL : IsLowerTriangularMat L)
    (hR : IsStrictUpperTriangularMat R) :
    (L + R).diagPart - (L + R).strictLowerNegPart = L ∧
      (L + R).strictUpperNegPart = -R ∧
      (L + R).gaussSeidelMatrix = -(L⁻¹ * R) := by
  have h1 : (L + R).diagPart - (L + R).strictLowerNegPart = L := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, not_lt_of_gt hij, hL i j hij]
    · simp [hR.diag_eq_zero i]
    · simp [hji, hji.ne', hR i j hji.le]
  have h2 : (L + R).strictUpperNegPart = -R := by
    ext i j
    by_cases hij : i < j
    · simp [hij, hL i j hij]
    · simp [hij, hR i j (not_lt.mp hij)]
  exact ⟨h1, h2, by rw [Matrix.gaussSeidelMatrix_def, h1, h2, Matrix.mul_neg]⟩

end MatrixPredicates

/-! ### Euclidean lifting and spectral-radius convergence equivalence -/

section EuclideanLifting

variable {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Continuous linear equivalence on `EuclideanSpace 𝕜 (Fin N)` induced by a lower-triangular
matrix $L$ with nonzero diagonal entries. -/
def triangularPrecondEquiv {L : Matrix (Fin N) (Fin N) 𝕜} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0) :
    EuclideanSpace 𝕜 (Fin N) ≃L[𝕜] EuclideanSpace 𝕜 (Fin N) :=
  L.toEuclideanCLE
    (by rw [hL.det_eq_prod_diag]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)

/-- Definitional formula for `triangularPrecondEquiv`. -/
theorem triangularPrecondEquiv_def {L : Matrix (Fin N) (Fin N) 𝕜} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0) :
    triangularPrecondEquiv hL hdiag =
      L.toEuclideanCLE
        (by rw [hL.det_eq_prod_diag]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i) := rfl

/-- Forward evaluation of `triangularPrecondEquiv` agrees with `L.toEuclideanLin`. -/
@[simp, grind =] theorem triangularPrecondEquiv_apply {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (v : EuclideanSpace 𝕜 (Fin N)) :
    triangularPrecondEquiv hL hdiag v = L.toEuclideanLin v := by simp [triangularPrecondEquiv_def]

/-- Inverse evaluation of `triangularPrecondEquiv` agrees with `L⁻¹.toEuclideanLin`. -/
@[simp, grind =] theorem triangularPrecondEquiv_symm_apply {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (v : EuclideanSpace 𝕜 (Fin N)) :
    (triangularPrecondEquiv hL hdiag).symm v = L⁻¹.toEuclideanLin v := by
  simp [triangularPrecondEquiv_def]

/-- Coercion of `triangularPrecondEquiv` to `EuclideanSpace 𝕜 (Fin N) →L[𝕜] _` is
`Matrix.toEuclideanCLM L`. -/
@[simp, grind =] theorem toContinuousLinearMap_triangularPrecondEquiv {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0) :
    (triangularPrecondEquiv hL hdiag).toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := 𝕜) L := by
  simp [triangularPrecondEquiv_def]

/-- Coercion of `(triangularPrecondEquiv hL hdiag).symm` is `Matrix.toEuclideanCLM L⁻¹`. -/
@[simp, grind =] theorem symm_toContinuousLinearMap_triangularPrecondEquiv
    {L : Matrix (Fin N) (Fin N) 𝕜} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0) :
    (triangularPrecondEquiv hL hdiag).symm.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) L⁻¹ := by
  ext v i; simp [Matrix.toEuclideanCLM_apply]

/-- On `EuclideanSpace`, `lrTotalOp` of lifted matrices $(L, R)$ equals
`Matrix.toEuclideanCLM (L + R)`. -/
theorem lrTotalOp_triangularPrecondEquiv {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (R : Matrix (Fin N) (Fin N) 𝕜) :
    lrTotalOp (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := 𝕜) R) =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (L + R) := by
  rw [lrTotalOp_def, toContinuousLinearMap_triangularPrecondEquiv, map_add]

/-- On `EuclideanSpace`, `lrIterOp` of lifted matrices $(L, R)$ equals
`Matrix.toEuclideanCLM (-(R * L⁻¹))`. -/
theorem lrIterOp_triangularPrecondEquiv {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (R : Matrix (Fin N) (Fin N) 𝕜) :
    lrIterOp (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := 𝕜) R) =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (-(R * L⁻¹)) := by
  rw [lrIterOp_def, symm_toContinuousLinearMap_triangularPrecondEquiv, map_neg, map_mul]; rfl

/-- Matrix representation of the $n$-th Left-Right partial-sum operator on `EuclideanSpace`. -/
theorem lrPartialSum_triangularPrecondEquiv {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (R : Matrix (Fin N) (Fin N) 𝕜) (n : ℕ) :
    lrPartialSum (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := 𝕜) R) n =
      Matrix.toEuclideanCLM (𝕜 := 𝕜)
        (L⁻¹ * ∑ k ∈ Finset.range (n + 1), (-(R * L⁻¹)) ^ k) := by
  rw [lrPartialSum_def, symm_toContinuousLinearMap_triangularPrecondEquiv,
    lrIterOp_triangularPrecondEquiv, map_mul, map_sum]
  simp_rw [map_pow]; rfl

/-- Flat-surface one-step exactness on `EuclideanSpace`: when $R = 0$, the zeroth partial sum
equals `(triangularPrecondEquiv hL hdiag).symm vInc = L⁻¹.toEuclideanLin vInc`. -/
theorem lrPartialSum_triangularPrecondEquiv_zero_right {L : Matrix (Fin N) (Fin N) 𝕜}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (vInc : EuclideanSpace 𝕜 (Fin N)) :
    lrPartialSum (triangularPrecondEquiv hL hdiag) 0 0 vInc =
      (triangularPrecondEquiv hL hdiag).symm vInc := by simp

end EuclideanLifting

section ComplexSpectralConvergence

variable {N : ℕ}

/-- Over any field, the spectrum of an upper-triangular matrix is the set of its diagonal
entries. -/
theorem spectrum_eq_range_diag_of_isUpperTriangular {K : Type*} [Field K]
    {M : Matrix (Fin N) (Fin N) K} (hM : M.IsUpperTriangular) :
    spectrum K M = Set.range M.diag := by
  ext μ
  rw [spectrum.mem_iff]
  have htri : (algebraMap K (Matrix (Fin N) (Fin N) K) μ - M).IsUpperTriangular := by
    intro i j hji
    have hij : i ≠ j := ne_of_gt hji
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hij, hM hji]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, Matrix.sub_apply, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_ne_zero, not_forall, not_not,
    Set.mem_range, Matrix.diag_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- When $\rho(-R L^{-1}) < 1$ and $L$ is lower triangular with nonzero diagonal, the total
discretized scattering matrix $L + R$ is automatically invertible (`IsUnit`). -/
theorem isUnit_add_of_spectralRadius_lt_one {L R : Matrix (Fin N) (Fin N) ℂ}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (hrho : spectralRadius ℂ (-(R * L⁻¹)) < 1) :
    IsUnit (L + R) := by
  have hLunit : IsUnit L := hL.isUnit_iff_forall_diag_ne_zero.mpr hdiag
  have hLdet : IsUnit L.det := L.isUnit_iff_isUnit_det.mp hLunit
  have h1not : (1 : ℂ) ∉ spectrum ℂ (-(R * L⁻¹)) := fun hmem ↦ by
    have hle : (‖(1 : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (-(R * L⁻¹)) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (-(R * L⁻¹))) ↦ (‖k‖₊ : ℝ≥0∞)) 1 hmem
    simp only [nnNorm_one, ENNReal.coe_one] at hle
    exact not_lt_of_ge hle hrho
  have h1sub : IsUnit (1 - -(R * L⁻¹)) := by
    simpa [Algebra.algebraMap_eq_smul_one] using spectrum.mem_iff.not.mp h1not
  have hfac : L + R = (1 - -(R * L⁻¹)) * L := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul L hLdet, Matrix.mul_one, sub_neg_eq_add]
  rw [hfac]; exact h1sub.mul hLunit

/-- **Necessary and sufficient spectral-radius convergence of discretized Left-Right splitting**:
for lower-triangular $L$ (`∀ i, L i i ≠ 0`), any $R : \mathrm{Matrix}\;(\mathrm{Fin}\;N)\;
(\mathrm{Fin}\;N)\;\mathbb{C}$, and invertible $L + R$, the partial sums `lrPartialSum` converge to
$(L + R)^{-1} v_{\mathrm{inc}}$ for every incident vector $v_{\mathrm{inc}}$ if and only if
$\rho(-R L^{-1}) < 1$. -/
theorem forall_tendsto_lrPartialSum_toEuclidean_iff_spectralRadius_lt_one
    {L R : Matrix (Fin N) (Fin N) ℂ} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0) (hA : IsUnit (L + R)) :
    (∀ vInc : EuclideanSpace ℂ (Fin N),
      Tendsto (fun n : ℕ ↦
          lrPartialSum (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) n vInc)
        atTop (𝓝 ((L + R)⁻¹.toEuclideanLin vInc))) ↔
      spectralRadius ℂ (-(R * L⁻¹)) < 1 := by
  let L_equiv := triangularPrecondEquiv hL hdiag
  let R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
  have hAdet : (L + R).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((L + R).isUnit_iff_isUnit_det.mp hA)
  let A_equiv := (L + R).toEuclideanCLE hAdet
  have hA_coe : A_equiv.toContinuousLinearMap = lrTotalOp L_equiv R_clm := by
    rw [Matrix.coe_toEuclideanCLE, lrTotalOp_triangularPrecondEquiv]
  have herr : ∀ (vInc : EuclideanSpace ℂ (Fin N)) (n : ℕ),
      lrPartialSum L_equiv R_clm n vInc - (L + R)⁻¹.toEuclideanLin vInc =
        -A_equiv.symm ((lrIterOp L_equiv R_clm ^ (n + 1)) vInc) := fun vInc n ↦ by
    rw [← Matrix.toEuclideanCLE_symm_apply (L + R) hAdet vInc]
    exact lrPartialSum_sub_symm_of_coe_eq hA_coe n vInc
  have hstep1 :
      (∀ vInc : EuclideanSpace ℂ (Fin N),
        Tendsto (fun n : ℕ ↦ lrPartialSum L_equiv R_clm n vInc)
          atTop (𝓝 ((L + R)⁻¹.toEuclideanLin vInc))) ↔
      (∀ vInc : EuclideanSpace ℂ (Fin N),
        Tendsto (fun n : ℕ ↦ (lrIterOp L_equiv R_clm ^ n) vInc) atTop (𝓝 0)) := by
    refine forall_congr' fun vInc ↦ ?_
    rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [herr vInc]
    rw [← tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (lrIterOp L_equiv R_clm ^ n) vInc) 1]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [Function.comp_def] using (A_equiv.continuous.neg.tendsto 0).comp h
    · simpa [Function.comp_def] using (A_equiv.symm.continuous.neg.tendsto 0).comp h
  rw [hstep1, ← Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  have hBpow : ∀ (n : ℕ) (vInc : EuclideanSpace ℂ (Fin N)),
      (lrIterOp L_equiv R_clm ^ n) vInc =
        WithLp.toLp 2 (((-(R * L⁻¹)) ^ n) *ᵥ vInc.ofLp) := fun n vInc ↦ by
    change (lrIterOp (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) ^ n)
      vInc = _
    rw [lrIterOp_triangularPrecondEquiv, ← map_pow, Matrix.toEuclideanCLM_apply]; rfl
  let eLp : EuclideanSpace ℂ (Fin N) ≃L[ℂ] (Fin N → ℂ) := EuclideanSpace.equiv (Fin N) ℂ
  refine ⟨fun h v ↦ ?_, fun h vInc ↦ ?_⟩
  · refine ((eLp.continuous.tendsto 0).comp (h (eLp.symm v))).congr fun n ↦ ?_
    rw [Function.comp_apply, hBpow]; rfl
  · refine ((eLp.symm.continuous.tendsto 0).comp (h (eLp vInc))).congr fun n ↦ ?_
    rw [Function.comp_apply, hBpow]; rfl

end ComplexSpectralConvergence

/-! ### Non-self-adjoint `2 × 2` convergent and divergent triangular scattering benchmarks -/

section BenchmarksFinTwo

/-- Parameterized $2 \times 2$ lower-triangular left-going scattering matrix
$L(c) = \begin{pmatrix} 1 & 0 \\ -c & 1 \end{pmatrix}$. -/
def lrBenchL (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -c, 1]

/-- Definitional formula for `lrBenchL`. -/
theorem lrBenchL_def (c : ℂ) : lrBenchL c = !![1, 0; -c, 1] := rfl

/-- Parameterized $2 \times 2$ strictly upper-triangular right-going scattering matrix
$R(d) = \begin{pmatrix} 0 & d \\ 0 & 0 \end{pmatrix}$. -/
def lrBenchR (d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, d; 0, 0]

/-- Definitional formula for `lrBenchR`. -/
theorem lrBenchR_def (d : ℂ) : lrBenchR d = !![0, d; 0, 0] := rfl

/-- `lrBenchL c` is lower triangular for every $c \in \mathbb{C}$. -/
theorem isLowerTriangularMat_lrBenchL (c : ℂ) :
    IsLowerTriangularMat (lrBenchL c) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [lrBenchL_def] at hij ⊢

/-- Every diagonal entry of `lrBenchL c` equals $1 \ne 0$. -/
theorem diag_ne_zero_lrBenchL (c : ℂ) : ∀ i : Fin 2, lrBenchL c i i ≠ 0 := fun i ↦ by
  fin_cases i <;> simp [lrBenchL_def]

/-- `lrBenchR d` is strictly upper triangular for every $d \in \mathbb{C}$. -/
theorem isStrictUpperTriangularMat_lrBenchR (d : ℂ) :
    IsStrictUpperTriangularMat (lrBenchR d) := fun i j hji ↦ by
  fin_cases i <;> fin_cases j <;> simp [lrBenchR_def] at hji ⊢

/-- Exact inverse `(lrBenchL c)⁻¹ = !![1, 0; c, 1]`. -/
theorem inv_lrBenchL (c : ℂ) : (lrBenchL c)⁻¹ = !![1, 0; c, 1] :=
  Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lrBenchL_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact data-space iterating matrix $-(R(d) L(c)^{-1}) =
\begin{pmatrix} -cd & -d \\ 0 & 0 \end{pmatrix}$. -/
theorem neg_mul_inv_lrBench (c d : ℂ) :
    -(lrBenchR d * (lrBenchL c)⁻¹) = !![-(c * d), -d; 0, 0] := by
  rw [inv_lrBenchL]
  ext i j; fin_cases i <;> fin_cases j <;> simp [lrBenchR_def, mul_comm]

/-- For every $d \ne 0$, the iterating matrix $B = -(R(d) L(c)^{-1})$ is non-Hermitian, and its
Euclidean operator `lrIterOp` is non-self-adjoint (`adjoint ≠ id`). -/
theorem lrIterOp_lrBench_adjoint_ne_self (c : ℂ) {d : ℂ} (hd : d ≠ 0) :
    (lrIterOp (triangularPrecondEquiv (isLowerTriangularMat_lrBenchL c) (diag_ne_zero_lrBenchL c))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (lrBenchR d))).adjoint ≠
    lrIterOp (triangularPrecondEquiv (isLowerTriangularMat_lrBenchL c) (diag_ne_zero_lrBenchL c))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (lrBenchR d)) := by
  rw [lrIterOp_triangularPrecondEquiv, Matrix.adjoint_toEuclideanCLM]
  intro heq
  have hmat : (-(lrBenchR d * (lrBenchL c)⁻¹))ᴴ = -(lrBenchR d * (lrBenchL c)⁻¹) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective heq
  have h01 := congr_fun (congr_fun hmat 0) 1
  rw [neg_mul_inv_lrBench] at h01
  have hd0 : -d = 0 := by simpa [Matrix.conjTranspose_apply] using h01.symm
  exact hd (neg_eq_zero.mp hd0)

/-- Determinant of the total $2 \times 2$ benchmark matrix `lrBenchL c + lrBenchR d` equals
$1 + cd$. -/
theorem det_add_lrBench (c d : ℂ) : (lrBenchL c + lrBenchR d).det = 1 + c * d := by
  rw [lrBenchL_def, lrBenchR_def]; simp [Matrix.det_fin_two]; ring

/-- `lrBenchL c + lrBenchR d` is invertible (`IsUnit`) iff $1 + cd \ne 0$. -/
theorem isUnit_add_lrBench_iff (c d : ℂ) :
    IsUnit (lrBenchL c + lrBenchR d) ↔ 1 + c * d ≠ 0 := by
  rw [(lrBenchL c + lrBenchR d).isUnit_iff_isUnit_det, det_add_lrBench, isUnit_iff_ne_zero]

/-- Exact spectral radius $\rho(-(R(d) L(c)^{-1})) = \|cd\|_+$. -/
theorem spectralRadius_neg_mul_inv_lrBench (c d : ℂ) :
    spectralRadius ℂ (-(lrBenchR d * (lrBenchL c)⁻¹)) = (‖c * d‖₊ : ℝ≥0∞) := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![-(c * d), -d; 0, 0]
  have hB_eq : -(lrBenchR d * (lrBenchL c)⁻¹) = B := neg_mul_inv_lrBench c d
  have hB_tri : B.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp [B] at hji ⊢
  have hspec : spectrum ℂ B = {-(c * d), 0} := by
    rw [spectrum_eq_range_diag_of_isUpperTriangular hB_tri]
    ext μ
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.diag_apply, B, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  rw [hB_eq, spectralRadius_eq_of_unital, hspec, _root_.iSup_insert, _root_.iSup_singleton,
    nnNorm_neg, nnNorm_zero, ENNReal.coe_zero]
  exact max_eq_left zero_le

/-- **Contractive non-self-adjoint `Fin 2` scattering benchmark (`‖B‖ < 1`)**: at
$c = 1/2, d = 1/4$, the iterating operator $B = -R L^{-1}$ is nonzero, non-self-adjoint, and
strictly contractive in Euclidean operator norm ($0 < \|B\| \le 3/8 < 1$), directly instantiating
`lrTotalEquiv` and its geometric Neumann series bound. -/
theorem contractive_nonSelfAdjoint_benchmark_fin_two :
    let L := lrBenchL (1 / 2 : ℂ)
    let R := lrBenchR (1 / 4 : ℂ)
    let hL := isLowerTriangularMat_lrBenchL (1 / 2 : ℂ)
    let hdiag := diag_ne_zero_lrBenchL (1 / 2 : ℂ)
    let L_equiv := triangularPrecondEquiv hL hdiag
    let R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
    IsStrictUpperTriangularMat R ∧
      IsUnit (L + R) ∧
      (lrIterOp L_equiv R_clm).adjoint ≠ lrIterOp L_equiv R_clm ∧
      0 < ‖lrIterOp L_equiv R_clm‖ ∧
      ‖lrIterOp L_equiv R_clm‖ < 1 := by
  intro L R hL hdiag L_equiv R_clm
  have hunit : IsUnit (L + R) := (isUnit_add_lrBench_iff (1 / 2 : ℂ) (1 / 4 : ℂ)).mpr (by norm_num)
  have hpos : 0 < ‖lrIterOp L_equiv R_clm‖ := by
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have happ : lrIterOp L_equiv R_clm e₁ = EuclideanSpace.single 0 (-(1 / 4 : ℂ)) := by
      ext i
      rw [show lrIterOp L_equiv R_clm = Matrix.toEuclideanCLM (𝕜 := ℂ) (-(R * L⁻¹)) from
        lrIterOp_triangularPrecondEquiv hL hdiag R]
      rw [neg_mul_inv_lrBench, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [e₁, EuclideanSpace.single]
    have hne : lrIterOp L_equiv R_clm e₁ ≠ 0 := by
      rw [happ]; intro h0
      have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0
      simp [EuclideanSpace.single] at h00
    exact pos_of_mul_pos_left
      ((norm_pos_iff.mpr hne).trans_le ((lrIterOp L_equiv R_clm).le_opNorm e₁)) (norm_nonneg e₁)
  have hlt : ‖lrIterOp L_equiv R_clm‖ < 1 := by
    have hle : ‖lrIterOp L_equiv R_clm‖ ≤ 3 / 8 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have h0 : (lrIterOp L_equiv R_clm x) 0 = -(1 / 8 : ℂ) * x 0 + -(1 / 4 : ℂ) * x 1 := by
        rw [show lrIterOp L_equiv R_clm = Matrix.toEuclideanCLM (𝕜 := ℂ) (-(R * L⁻¹)) from
          lrIterOp_triangularPrecondEquiv hL hdiag R]
        rw [neg_mul_inv_lrBench, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
        dsimp; ring
      have h1 : (lrIterOp L_equiv R_clm x) 1 = 0 := by
        rw [show lrIterOp L_equiv R_clm = Matrix.toEuclideanCLM (𝕜 := ℂ) (-(R * L⁻¹)) from
          lrIterOp_triangularPrecondEquiv hL hdiag R]
        rw [neg_mul_inv_lrBench, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
        simp
      have h0_le : ‖(lrIterOp L_equiv R_clm x) 0‖ ≤ 3 / 8 * ‖x‖ := by
        rw [h0]
        have ht := norm_add_le (-(1 / 8 : ℂ) * x 0) (-(1 / 4 : ℂ) * x 1)
        simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat] at ht
        linarith [PiLp.norm_apply_le x 0, PiLp.norm_apply_le x 1]
      have hsq : ‖lrIterOp L_equiv R_clm x‖ ^ 2 ≤ (3 / 8 * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h1, norm_zero, sq (0 : ℝ), mul_zero,
          add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) h0_le 2
      nlinarith [norm_nonneg (lrIterOp L_equiv R_clm x), norm_nonneg x]
    linarith
  exact ⟨isStrictUpperTriangularMat_lrBenchR (1 / 4 : ℂ), hunit,
    lrIterOp_lrBench_adjoint_ne_self (1 / 2 : ℂ) (by norm_num), hpos, hlt⟩

/-- **Convergent non-self-adjoint `Fin 2` scattering benchmark (`|λ| = 1 / 2 < 1`)**: at
$c = 1/4, d = 2$, the iterating operator $B = -R L^{-1}$ is non-self-adjoint and even has
Euclidean operator norm $\|B\| > 1$, yet $\rho(B) = 1/2 < 1$ so `lrPartialSum` converges to
$(L + R)^{-1} v_{\mathrm{inc}}$ for every $v_{\mathrm{inc}}$. -/
theorem convergent_nonSelfAdjoint_benchmark_fin_two :
    let L := lrBenchL (1 / 4 : ℂ)
    let R := lrBenchR (2 : ℂ)
    let hL := isLowerTriangularMat_lrBenchL (1 / 4 : ℂ)
    let hdiag := diag_ne_zero_lrBenchL (1 / 4 : ℂ)
    let L_equiv := triangularPrecondEquiv hL hdiag
    let R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
    IsStrictUpperTriangularMat R ∧
      IsUnit (L + R) ∧
      (lrIterOp L_equiv R_clm).adjoint ≠ lrIterOp L_equiv R_clm ∧
      1 < ‖lrIterOp L_equiv R_clm‖ ∧
      spectralRadius ℂ (-(R * L⁻¹)) < 1 ∧
      ∀ vInc : EuclideanSpace ℂ (Fin 2),
        Tendsto (fun n : ℕ ↦ lrPartialSum L_equiv R_clm n vInc)
          atTop (𝓝 ((L + R)⁻¹.toEuclideanLin vInc)) := by
  intro L R hL hdiag L_equiv R_clm
  have hunit : IsUnit (L + R) := (isUnit_add_lrBench_iff (1 / 4 : ℂ) 2).mpr (by norm_num)
  have hrho : spectralRadius ℂ (-(R * L⁻¹)) < 1 := by
    rw [spectralRadius_neg_mul_inv_lrBench, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe,
      coe_nnNorm]
    norm_num
  have hop : 1 < ‖lrIterOp L_equiv R_clm‖ := by
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hBe₁ : ‖lrIterOp L_equiv R_clm e₁‖ = 2 := by
      have happ : lrIterOp L_equiv R_clm e₁ = EuclideanSpace.single 0 (-2 : ℂ) := by
        ext i
        rw [show lrIterOp L_equiv R_clm = Matrix.toEuclideanCLM (𝕜 := ℂ) (-(R * L⁻¹)) from
          lrIterOp_triangularPrecondEquiv hL hdiag R]
        rw [neg_mul_inv_lrBench, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
        fin_cases i <;> simp [e₁, EuclideanSpace.single]
      have hsq : ‖lrIterOp L_equiv R_clm e₁‖ ^ 2 = 2 ^ 2 := by
        rw [happ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [EuclideanSpace.single]
      nlinarith [norm_nonneg (lrIterOp L_equiv R_clm e₁)]
    have hle := (lrIterOp L_equiv R_clm).le_opNorm e₁
    rw [he₁, mul_one, hBe₁] at hle
    linarith
  exact ⟨isStrictUpperTriangularMat_lrBenchR 2, hunit,
    lrIterOp_lrBench_adjoint_ne_self (1 / 4 : ℂ) two_ne_zero, hop, hrho,
    (forall_tendsto_lrPartialSum_toEuclidean_iff_spectralRadius_lt_one hL hdiag hunit).mpr hrho⟩

/-- **Divergent non-self-adjoint `Fin 2` scattering benchmark (`|λ| = 2 > 1`)**: at $c = 2, d = 1$,
the full scattering matrix $L + R$ remains well-posed and invertible ($\det(L + R) = 3 \ne 0$),
while the non-self-adjoint iterating operator has $\rho(-R L^{-1}) = 2 > 1$ and the Left-Right
Neumann series diverges on the dilating eigenmode $e_0 = (1, 0)^{\mathsf{T}}$. -/
theorem divergent_nonSelfAdjoint_benchmark_fin_two :
    let L := lrBenchL (2 : ℂ)
    let R := lrBenchR (1 : ℂ)
    let hL := isLowerTriangularMat_lrBenchL (2 : ℂ)
    let hdiag := diag_ne_zero_lrBenchL (2 : ℂ)
    let L_equiv := triangularPrecondEquiv hL hdiag
    let R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    IsStrictUpperTriangularMat R ∧
      IsUnit (L + R) ∧
      (lrIterOp L_equiv R_clm).adjoint ≠ lrIterOp L_equiv R_clm ∧
      1 < spectralRadius ℂ (-(R * L⁻¹)) ∧
      lrIterOp L_equiv R_clm e₀ = (-2 : ℂ) • e₀ ∧
      (L + R)⁻¹.toEuclideanLin e₀ = (1 / 3 : ℂ) • L_equiv.symm e₀ ∧
      ¬ Tendsto (fun n : ℕ ↦ lrPartialSum L_equiv R_clm n e₀)
          atTop (𝓝 ((L + R)⁻¹.toEuclideanLin e₀)) := by
  intro L R hL hdiag L_equiv R_clm e₀
  have hunit : IsUnit (L + R) := (isUnit_add_lrBench_iff (2 : ℂ) 1).mpr (by norm_num)
  have hrho : 1 < spectralRadius ℂ (-(R * L⁻¹)) := by
    rw [spectralRadius_neg_mul_inv_lrBench, ENNReal.one_lt_coe_iff, ← NNReal.coe_lt_coe,
      coe_nnNorm]
    norm_num
  have heig : lrIterOp L_equiv R_clm e₀ = (-2 : ℂ) • e₀ := by
    ext i
    rw [show lrIterOp L_equiv R_clm = Matrix.toEuclideanCLM (𝕜 := ℂ) (-(R * L⁻¹)) from
      lrIterOp_triangularPrecondEquiv hL hdiag R]
    rw [neg_mul_inv_lrBench, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [e₀, EuclideanSpace.single]
  have hexact : (L + R)⁻¹.toEuclideanLin e₀ = (1 / 3 : ℂ) • L_equiv.symm e₀ := by
    have hAdet : (L + R).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((L + R).isUnit_iff_isUnit_det.mp hunit)
    rw [← Matrix.toEuclideanCLE_symm_apply (L + R) hAdet e₀,
      ContinuousLinearEquiv.symm_apply_eq]
    symm
    rw [Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply,
      ← lrTotalOp_triangularPrecondEquiv hL hdiag R]
    change lrTotalOp L_equiv R_clm ((1 / 3 : ℂ) • L_equiv.symm e₀) = e₀
    rw [map_smul, lrTotalOp_apply, L_equiv.apply_symm_apply]
    have hRe₀ : R_clm (L_equiv.symm e₀) = (2 : ℂ) • e₀ := by
      have hneg : -R_clm (L_equiv.symm e₀) = (-2 : ℂ) • e₀ := heig
      calc
        R_clm (L_equiv.symm e₀) = -(-R_clm (L_equiv.symm e₀)) := (neg_neg _).symm
        _ = -((-2 : ℂ) • e₀) := by rw [hneg]
        _ = (2 : ℂ) • e₀ := by rw [← neg_smul]; norm_num
    rw [hRe₀]; ext i; simp; ring
  have hdiv : ¬ Tendsto (fun n : ℕ ↦ lrPartialSum L_equiv R_clm n e₀)
      atTop (𝓝 ((L + R)⁻¹.toEuclideanLin e₀)) := by
    intro hconv
    have hres := (tendsto_symm_iff_tendsto_norm_incidentResidual_zero
      ((L + R).toEuclideanCLE (isUnit_iff_ne_zero.mp ((L + R).isUnit_iff_isUnit_det.mp hunit)))
      (fun n ↦ lrPartialSum L_equiv R_clm n e₀) e₀).mp
      (by simpa [Matrix.toEuclideanCLE_symm_apply] using hconv)
    have hpow : ∀ k : ℕ, (lrIterOp L_equiv R_clm ^ k) e₀ = ((-2 : ℂ) ^ k) • e₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig, smul_smul, pow_succ', mul_comm]
    have hnorm_res : ∀ n : ℕ,
        ‖incidentResidual
          ((L + R).toEuclideanCLE
            (isUnit_iff_ne_zero.mp ((L + R).isUnit_iff_isUnit_det.mp hunit))).toContinuousLinearMap
          (lrPartialSum L_equiv R_clm n e₀) e₀‖ = 2 ^ (n + 1) := fun n ↦ by
      rw [Matrix.coe_toEuclideanCLE, ← lrTotalOp_triangularPrecondEquiv hL hdiag R,
        incidentResidual_lrPartialSum, norm_neg, hpow (n + 1), norm_smul, Complex.norm_pow]
      simp [e₀]
    simp_rw [hnorm_res] at hres
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := fun n ↦
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hlim := ge_of_tendsto' hres hge
    linarith
  exact ⟨isStrictUpperTriangularMat_lrBenchR 1, hunit,
    lrIterOp_lrBench_adjoint_ne_self (2 : ℂ) one_ne_zero, hrho, heig, hexact, hdiv⟩

end BenchmarksFinTwo

end DiscretizedTriangular

end Papers.arxiv_2508_12342
