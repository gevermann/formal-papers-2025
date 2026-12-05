module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2511_12646.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Kuramoto Differential Calculus, Lipschitz Bounds, and Graph-Isomorphism Invariance

This module formalizes the differential calculus, Hessian identities, Lipschitz regularity,
global-minimizer characterization, and graph-isomorphism invariance of the homogeneous Kuramoto
model in Sections 1 and 3 of Wu–Brandes (`arXiv:2511.12646`), establishing:

1. **Analyticity, Smoothness, and Differential Calculus**: `kuramotoEnergy` is real-analytic and
   `C^ω` (`ContDiff ℝ ⊤`), with gradient `-kuramotoRHS`, equilibrium/FOSP equivalence
   (`isEquilibrium_iff_isFOSP`), Jacobian `kuramotoJacobian`, Hessian operator represented in the
   standard orthonormal basis by `kuramotoHessian`, quadratic form
   `⟪H(θ) x, x⟫ = (1 / 2) ∑_{i,j} A_{ij} cos(θ_i - θ_j) (x_i - x_j)^2`, and rotational kernel
   relations `J(θ) 1 = 0` and `H(θ) 1 = 0`.
2. **Lipschitz Regularity and Global Minimizers**: `kuramotoRHS G` is `(Fintype.card V)`-Lipschitz,
   `kuramotoEnergy G` has `(Fintype.card V)`-Lipschitz gradient and `(2 * Fintype.card V)`-Lipschitz
   Hessian, and on connected graphs its global minimizers (energy `0`) are precisely the fully
   synchronized states.
3. **Graph-Isomorphism Invariance**: `Iso.isSOSP_iff`,
   `Iso.isSecondOrderGloballySynchronizing_iff`, and `Iso.isGloballySynchronizing_iff`.

## Main declarations

- `Papers.arxiv_2511_12646.contDiff_kuramotoEnergy`,
  `Papers.arxiv_2511_12646.analyticOnNhd_kuramotoEnergy`,
  `Papers.arxiv_2511_12646.hasGradientAt_kuramotoEnergy`,
  `Papers.arxiv_2511_12646.gradient_kuramotoEnergy_eq_neg_kuramotoRHS`,
  `Papers.arxiv_2511_12646.isEquilibrium_iff_isFOSP`,
  `Papers.arxiv_2511_12646.hasFDerivAt_kuramotoRHS`,
  `Papers.arxiv_2511_12646.hessianOperator_kuramotoEnergy_eq`,
  `Papers.arxiv_2511_12646.toMatrix_hessianOperator_kuramotoEnergy`,
  `Papers.arxiv_2511_12646.hessian_eq_kuramotoHessian`,
  `Papers.arxiv_2511_12646.inner_hessianOperator_kuramotoEnergy`,
  `Papers.arxiv_2511_12646.isSOSP_iff_posSemidef`,
  `Papers.arxiv_2511_12646.kuramotoJacobian_mulVec_one`,
  `Papers.arxiv_2511_12646.kuramotoHessian_mulVec_one`.
- `Papers.arxiv_2511_12646.lipschitzWith_kuramotoRHS`,
  `Papers.arxiv_2511_12646.hasLipschitzGrad_kuramotoEnergy`,
  `Papers.arxiv_2511_12646.hasLipschitzHessian_kuramotoEnergy`,
  `Papers.arxiv_2511_12646.kuramotoEnergy_eq_zero_iff_isFullySynchronized`,
  `Papers.arxiv_2511_12646.isMinOn_univ_kuramotoEnergy_iff_isFullySynchronized`.
- `Papers.arxiv_2511_12646.Iso.isSOSP_iff`,
  `Papers.arxiv_2511_12646.Iso.isSecondOrderGloballySynchronizing_iff`,
  `Papers.arxiv_2511_12646.Iso.isGloballySynchronizing_iff`.

## Source correspondence

- `01_introduction.tex`: `\label{E}` gradient-flow identity and global minimizer characterization
  (`01_introduction.tex:99-106`).
- `03_kuramoto.tex`: Remark on rotational zero eigenvalue (`03_kuramoto.tex:30-32`), Proposition
  `\label{hessian}` (`03_kuramoto.tex:44-69`), Proposition 3.6 (`03_kuramoto.tex:76-81`), and
  real-analyticity (`03_kuramoto.tex:83`).

## Formalization Notes

None in this module (see `KuramotoStability` for Proposition `\label{second-order1}`).
-/

public section

namespace Papers.arxiv_2511_12646

open MeasureTheory Filter Metric Set
open scoped Matrix NNReal Topology

private lemma cos_sub_swap (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
  rw [← Real.cos_neg, neg_sub]

private lemma sin_sub_swap (a b : ℝ) : Real.sin (a - b) = -Real.sin (b - a) := by
  rw [← Real.sin_neg, neg_sub]

private lemma adjMatrix_symm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.adjMatrix ℝ j i = G.adjMatrix ℝ i j := by
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

/-! ### Smoothness, Analyticity, and Differential Calculus -/

section DifferentialCalculus

variable {V : Type*} [Fintype V]

/-- The homogeneous Kuramoto energy `kuramotoEnergy G` is `C^ω` (`ContDiff ℝ ⊤`). -/
theorem contDiff_kuramotoEnergy (G : SimpleGraph V) : ContDiff ℝ ⊤ (kuramotoEnergy G) := by
  classical
  rw [show kuramotoEnergy G = fun θ : EuclideanSpace ℝ V ↦
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (1 - Real.cos (θ i - θ j)) from
    funext fun θ ↦ kuramotoEnergy_def G θ]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff))))

/-- The homogeneous Kuramoto energy `kuramotoEnergy G` is real-analytic on
`EuclideanSpace ℝ V`. -/
theorem analyticOnNhd_kuramotoEnergy (G : SimpleGraph V) :
    AnalyticOnNhd ℝ (kuramotoEnergy G) Set.univ :=
  (contDiff_kuramotoEnergy G).analyticOnNhd

/-- The homogeneous Kuramoto vector field `kuramotoRHS G` is `C^ω` (`ContDiff ℝ ⊤`). -/
theorem contDiff_kuramotoRHS (G : SimpleGraph V) : ContDiff ℝ ⊤ (kuramotoRHS G) := by
  classical
  rw [show kuramotoRHS G = fun θ : EuclideanSpace ℝ V ↦ (EuclideanSpace.equiv V ℝ).symm
      (fun i ↦ ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ j - θ i)) from
    funext fun θ ↦ kuramotoRHS_def G θ]
  exact (EuclideanSpace.equiv V ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    ContDiff.sum fun j _ ↦ contDiff_const.mul (Real.contDiff_sin.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)))

/-- Exact gradient of `kuramotoEnergy G` at `θ`:
`HasGradientAt (kuramotoEnergy G) (-kuramotoRHS G θ) θ`. -/
theorem hasGradientAt_kuramotoEnergy (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    HasGradientAt (kuramotoEnergy G) (-kuramotoRHS G θ) θ := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt, show kuramotoEnergy G = fun x : EuclideanSpace ℝ V ↦
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (1 - Real.cos (x i - x j)) from
    funext fun x ↦ kuramotoEnergy_def G x]
  let termDeriv : V → V → EuclideanSpace ℝ V →L[ℝ] ℝ := fun i j ↦
    (G.adjMatrix ℝ i j * Real.sin (θ i - θ j)) •
      (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j)
  have hterm : ∀ i j : V, HasFDerivAt
      (fun x : EuclideanSpace ℝ V ↦ G.adjMatrix ℝ i j * (1 - Real.cos (x i - x j)))
      (termDeriv i j) θ := fun i j ↦ by
    have hdiff := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := θ)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := θ))
    have hcos : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (θ i - θ j)) (θ i - θ j) := by
      simpa using (Real.hasDerivAt_cos (θ i - θ j)).const_sub 1
    simpa [termDeriv, mul_smul] using (hcos.comp_hasFDerivAt θ hdiff).const_mul (G.adjMatrix ℝ i j)
  refine ((HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, smul_eq_mul, termDeriv, sub_apply, EuclideanSpace.coe_proj,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.neg_apply, RCLike.inner_apply,
    conj_trivial, kuramotoRHS_apply]
  have hswap : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ i - θ j) * v j) =
      -(∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ i - θ j) * v i) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjMatrix_symm G i j, sin_sub_swap (θ j) (θ i)]; ring
  have hsplit : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ i - θ j) * (v i - v j)) =
      (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ i - θ j) * v i) -
        (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ i - θ j) * v j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hrhs_eq : (∑ i : V, v i * -(∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ j - θ i))) =
      ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ i - θ j) * v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sin_sub_swap (θ j) (θ i)]; ring
  rw [hsplit, hswap, hrhs_eq]; ring

/-- The gradient of `kuramotoEnergy G` at `θ` equals `-kuramotoRHS G θ`. -/
theorem gradient_kuramotoEnergy_eq_neg_kuramotoRHS (G : SimpleGraph V)
    (θ : EuclideanSpace ℝ V) :
    gradient (kuramotoEnergy G) θ = -kuramotoRHS G θ :=
  (hasGradientAt_kuramotoEnergy G θ).gradient

/-- Proposition 3.6 (`03_kuramoto.tex:76-81`): `θ` is an equilibrium of the Kuramoto model iff it
is a first-order stationary point of `kuramotoEnergy G`. -/
theorem isEquilibrium_iff_isFOSP (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    IsEquilibrium G θ ↔ IsFOSP G θ := by
  rw [isEquilibrium_iff_kuramotoRHS_eq_zero, isFOSP_iff,
    gradient_kuramotoEnergy_eq_neg_kuramotoRHS, neg_eq_zero]

/-- Fréchet derivative of `kuramotoRHS G` at `θ` equals the continuous linear map induced by
`kuramotoJacobian G θ`. -/
theorem hasFDerivAt_kuramotoRHS (G : SimpleGraph V) [DecidableEq V]
    (θ : EuclideanSpace ℝ V) :
    HasFDerivAt (kuramotoRHS G)
      ((kuramotoJacobian G θ).toEuclideanLin.toContinuousLinearMap) θ := by
  classical
  rw [show kuramotoRHS G = fun x : EuclideanSpace ℝ V ↦ (EuclideanSpace.equiv V ℝ).symm
      (fun i ↦ ∑ j : V, G.adjMatrix ℝ i j * Real.sin (x j - x i)) from
    funext fun x ↦ kuramotoRHS_def G x]
  let coordDeriv : V → EuclideanSpace ℝ V →L[ℝ] ℝ := fun i ↦
    ∑ j : V, (G.adjMatrix ℝ i j * Real.cos (θ j - θ i)) •
      (EuclideanSpace.proj (𝕜 := ℝ) j - EuclideanSpace.proj (𝕜 := ℝ) i)
  have hcoord : ∀ i : V, HasFDerivAt
      (fun x : EuclideanSpace ℝ V ↦ ∑ j : V, G.adjMatrix ℝ i j * Real.sin (x j - x i))
      (coordDeriv i) θ := fun i ↦ HasFDerivAt.fun_sum fun j _ ↦ by
    have hdiff := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := θ)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := θ))
    simpa [mul_smul] using
      ((Real.hasDerivAt_sin (θ j - θ i)).comp_hasFDerivAt θ hdiff).const_mul (G.adjMatrix ℝ i j)
  refine ((EuclideanSpace.equiv V ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ
    (hasFDerivAt_pi.mpr hcoord)).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, coordDeriv, sum_apply, smul_apply, smul_eq_mul, sub_apply,
    EuclideanSpace.coe_proj]
  have hdiag : G.adjMatrix ℝ i i * Real.cos (θ i - θ i) * v i = 0 := by
    simp [SimpleGraph.adjMatrix_apply]
  have hsum_j : (∑ j : V, kuramotoJacobian G θ i j * v j) =
      -(∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k) * v i) +
        ∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * v j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ kuramotoJacobian G θ i j * v j)
      (Finset.mem_univ i), kuramotoJacobian_apply_diag, neg_mul, ← Finset.sum_mul]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * v j) (Finset.mem_univ i), hdiag,
      zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [kuramotoJacobian_apply_ne G θ (Finset.ne_of_mem_erase hj).symm]
  rw [hsum_j, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cos_sub_swap (θ j) (θ i)]; ring

/-- The Hilbert-space Hessian operator of `kuramotoEnergy G` at `θ` equals the continuous
linear map induced by `kuramotoHessian G θ`. -/
theorem hessianOperator_kuramotoEnergy_eq (G : SimpleGraph V) [DecidableEq V]
    (θ : EuclideanSpace ℝ V) :
    TauCeti.hessianOperator (kuramotoEnergy G) θ =
      (kuramotoHessian G θ).toEuclideanLin.toContinuousLinearMap := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad : gradient (kuramotoEnergy G) = -kuramotoRHS G :=
    funext fun x ↦ gradient_kuramotoEnergy_eq_neg_kuramotoRHS G x
  rw [hgrad, ((hasFDerivAt_kuramotoRHS G θ).neg).fderiv]
  ext v i; simp [kuramotoJacobian_eq_neg_kuramotoHessian]

/-- Matrix representation of `TauCeti.hessianOperator (kuramotoEnergy G) θ` in the standard
orthonormal basis `EuclideanSpace.basisFun V ℝ` is `kuramotoHessian G θ` (Proposition
`\label{hessian}`). -/
theorem toMatrix_hessianOperator_kuramotoEnergy (G : SimpleGraph V) [DecidableEq V]
    (θ : EuclideanSpace ℝ V) :
    LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis
      (TauCeti.hessianOperator (kuramotoEnergy G) θ).toLinearMap =
      kuramotoHessian G θ := by
  rw [hessianOperator_kuramotoEnergy_eq]
  change LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
    (EuclideanSpace.basisFun V ℝ).toBasis (kuramotoHessian G θ).toEuclideanLin =
    kuramotoHessian G θ
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.toMatrix_toLin _ _ _

/-- Coordinate entry formula for the second Fréchet derivative of `kuramotoEnergy G`
(Proposition `\label{hessian}`, `03_kuramoto.tex:44-52`). -/
theorem hessian_eq_kuramotoHessian (G : SimpleGraph V) [DecidableEq V]
    (θ : EuclideanSpace ℝ V) (i j : V) :
    fderiv ℝ (fderiv ℝ (kuramotoEnergy G)) θ
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      kuramotoHessian G θ i j := by
  rw [← TauCeti.hessianOperator_single_apply
    ((contDiff_kuramotoEnergy G).contDiffAt.of_le le_top) i j,
    hessianOperator_kuramotoEnergy_eq]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Quadratic form of the Hessian operator of `kuramotoEnergy G`:
`⟪H(θ) x, x⟫ = (1 / 2) ∑_{i, j} A_{ij} cos(θ_i - θ_j) (x_i - x_j)^2`. -/
theorem inner_hessianOperator_kuramotoEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ x : EuclideanSpace ℝ V) :
    inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x) x =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) ^ 2 := by
  let := Classical.decEq V
  rw [hessianOperator_kuramotoEnergy_eq]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  have hrow : ∀ i : V, (∑ j : V, kuramotoHessian G θ i j * x j) =
      ∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) := by
    intro i
    have hdiag : G.adjMatrix ℝ i i * Real.cos (θ i - θ i) * x i = 0 := by
      simp [SimpleGraph.adjMatrix_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ kuramotoHessian G θ i j * x j)
      (Finset.mem_univ i), kuramotoHessian_apply_diag]
    have hrest : (∑ j ∈ Finset.univ.erase i, kuramotoHessian G θ i j * x j) =
        -∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * x j := by
      rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase Finset.univ
        (fun j ↦ -(G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * x j)) (Finset.mem_univ i),
        show -(G.adjMatrix ℝ i i * Real.cos (θ i - θ i) * x i) = 0 by rw [hdiag, neg_zero],
        zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [kuramotoHessian_apply_ne G θ (Finset.ne_of_mem_erase hj).symm]; ring
    rw [hrest, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let S1 := ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i ^ 2 - x i * x j)
  let S2 := ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x j ^ 2 - x i * x j)
  let S3 := ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) ^ 2
  have hfirst : (∑ i : V, x i * ∑ j : V, kuramotoHessian G θ i j * x j) = S1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrow i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : S1 = S2 := by
    dsimp only [S1, S2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjMatrix_symm G i j, cos_sub_swap (θ j) (θ i)]; ring
  have h2 : S3 = S1 + S2 := by
    dsimp only [S1, S2, S3]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfirst]
  change S1 = (1 / 2 : ℝ) * S3
  linarith

/-- `IsSOSP G θ` is equivalent to `IsEquilibrium G θ` together with positive semidefiniteness
of `kuramotoHessian G θ`. -/
theorem isSOSP_iff_posSemidef (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    IsSOSP G θ ↔ IsEquilibrium G θ ∧ (kuramotoHessian G θ).PosSemidef := by
  classical
  rw [isSOSP_iff, gradient_kuramotoEnergy_eq_neg_kuramotoRHS, neg_eq_zero,
    ← isEquilibrium_iff_kuramotoRHS_eq_zero, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun _ ↦ ?_
  have hherm : (kuramotoHessian G θ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_kuramotoHessian G θ).eq
  simp only [hherm, true_and]
  constructor
  · intro h v
    have hv := h (WithLp.toLp 2 v)
    rw [hessianOperator_kuramotoEnergy_eq] at hv
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, Matrix.mulVec] using hv
  · intro h x
    have hx := h x.ofLp
    rw [hessianOperator_kuramotoEnergy_eq]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, Matrix.mulVec] using hx

/-- The all-ones vector lies in the kernel of `kuramotoJacobian G θ`. -/
theorem kuramotoJacobian_mulVec_one (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    (kuramotoJacobian G θ) *ᵥ (fun _ ↦ 1) = 0 := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ kuramotoJacobian G θ i j) (Finset.mem_univ i),
    kuramotoJacobian_apply_diag]
  have hrest : (∑ j ∈ Finset.univ.erase i, kuramotoJacobian G θ i j) =
      ∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ G.adjMatrix ℝ i j * Real.cos (θ i - θ j))
      (Finset.mem_univ i), show G.adjMatrix ℝ i i * Real.cos (θ i - θ i) = 0 by
        simp [SimpleGraph.adjMatrix_apply], zero_add]
    exact Finset.sum_congr rfl fun j hj ↦
      kuramotoJacobian_apply_ne G θ (Finset.ne_of_mem_erase hj).symm
  rw [hrest, neg_add_cancel]

/-- The all-ones vector lies in the kernel of `kuramotoHessian G θ`. -/
theorem kuramotoHessian_mulVec_one (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    (kuramotoHessian G θ) *ᵥ (fun _ ↦ 1) = 0 := by
  have h := congrArg Neg.neg (kuramotoJacobian_mulVec_one G θ)
  rwa [← Matrix.neg_mulVec, kuramotoJacobian_eq_neg_kuramotoHessian, neg_neg, neg_zero] at h

end DifferentialCalculus

/-! ### Lipschitz Bounds and Zero-Energy / Global-Minimizer Characterization -/

section LipschitzAndMinimizers

variable {V : Type*} [Fintype V]

private lemma sum_sub_sq_le (x : EuclideanSpace ℝ V) :
    ∑ i : V, ∑ j : V, (x i - x j) ^ 2 ≤ 2 * (Fintype.card V : ℝ) * ‖x‖ ^ 2 := by
  have hid : (∑ i : V, ∑ j : V, (x i - x j) ^ 2) =
      2 * (Fintype.card V : ℝ) * (∑ i : V, (x i) ^ 2) - 2 * (∑ i : V, x i) ^ 2 := by
    have hsplit : (∑ i : V, ∑ j : V, (x i - x j) ^ 2) =
        (∑ i : V, ∑ _j : V, (x i) ^ 2) - 2 * (∑ i : V, ∑ j : V, x i * x j) +
          ∑ _i : V, ∑ j : V, (x j) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have h1 : (∑ i : V, ∑ _j : V, (x i) ^ 2) = (Fintype.card V : ℝ) * ∑ i : V, (x i) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    have h2 : (∑ _i : V, ∑ j : V, (x j) ^ 2) = (Fintype.card V : ℝ) * ∑ j : V, (x j) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : (∑ i : V, ∑ j : V, x i * x j) = (∑ i : V, x i) ^ 2 := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsplit, h1, h2, h3]; ring
  rw [hid, EuclideanSpace.real_norm_sq_eq]
  linarith [sq_nonneg (∑ i : V, x i)]

private lemma sum_abs_sub_mul_abs_sub_le (x y : EuclideanSpace ℝ V) :
    ∑ i : V, ∑ j : V, |x i - x j| * |y i - y j| ≤ 2 * (Fintype.card V : ℝ) * ‖x‖ * ‖y‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
    (fun p : V × V ↦ |x p.1 - x p.2|) (fun p : V × V ↦ |y p.1 - y p.2|)
  have hx : (∑ p : V × V, |x p.1 - x p.2| ^ 2) ≤ 2 * (Fintype.card V : ℝ) * ‖x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; simpa [sq_abs] using sum_sub_sq_le x
  have hy : (∑ p : V × V, |y p.1 - y p.2| ^ 2) ≤ 2 * (Fintype.card V : ℝ) * ‖y‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; simpa [sq_abs] using sum_sub_sq_le y
  have hsq : (∑ i : V, ∑ j : V, |x i - x j| * |y i - y j|) ^ 2 ≤
      (2 * (Fintype.card V : ℝ) * ‖x‖ * ‖y‖) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun p : V × V ↦ |x p.1 - x p.2| * |y p.1 - y p.2|)]
    calc (∑ p : V × V, |x p.1 - x p.2| * |y p.1 - y p.2|) ^ 2
        ≤ (∑ p : V × V, |x p.1 - x p.2| ^ 2) * ∑ p : V × V, |y p.1 - y p.2| ^ 2 := hcs
      _ ≤ (2 * (Fintype.card V : ℝ) * ‖x‖ ^ 2) * (2 * (Fintype.card V : ℝ) * ‖y‖ ^ 2) :=
          mul_le_mul hx hy (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (2 * (Fintype.card V : ℝ) * ‖x‖ * ‖y‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma inner_hessianOperator_bilin (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ x y : EuclideanSpace ℝ V) :
    inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x) y =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) * (y i - y j) := by
  have hsym := PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt
    (.of_forall fun z ↦ (hasGradientAt_kuramotoEnergy G z).differentiableAt)
    (((contDiff_kuramotoEnergy G).contDiffAt (x := θ).gradient_right (m := 1)
      le_top).differentiableAt one_ne_zero)
  have hxy : inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x) y =
      inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ y) x :=
    (hsym x y).trans (real_inner_comm _ _)
  have hpol : inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x) y =
      (1 / 2 : ℝ) * (inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ (x + y)) (x + y) -
        inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x) x -
        inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ y) y) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hxy]; ring
  rw [hpol, inner_hessianOperator_kuramotoEnergy, inner_hessianOperator_kuramotoEnergy,
    inner_hessianOperator_kuramotoEnergy, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  have hsub : (∑ i : V, (∑ j : V,
      G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * ((x + y) i - (x + y) j) ^ 2 -
      ∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) ^ 2 -
      ∑ j : V, G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (y i - y j) ^ 2)) =
      ∑ i : V, ∑ j : V,
        2 * (G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) * (y i - y j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.add_apply]; ring
  rw [hsub]; simp_rw [← Finset.mul_sum]; ring

omit [Fintype V] in
private lemma adjMatrix_abs_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    |G.adjMatrix ℝ i j| ≤ 1 := by
  simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

private lemma norm_hessianOperator_kuramotoEnergy_le (G : SimpleGraph V)
    (θ : EuclideanSpace ℝ V) :
    ‖TauCeti.hessianOperator (kuramotoEnergy G) θ‖ ≤ (Fintype.card V : ℝ) := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x ↦ ?_
  let Hx := TauCeti.hessianOperator (kuramotoEnergy G) θ x
  have hinner : ‖Hx‖ ^ 2 ≤ (Fintype.card V : ℝ) * ‖x‖ * ‖Hx‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_hessianOperator_bilin]
    calc (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) * (Hx i - Hx j)
        ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            |G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) * (Hx i - Hx j)| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ le_abs_self _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, |x i - x j| * |Hx i - Hx j| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
          have h1 : |G.adjMatrix ℝ i j| * |Real.cos (θ i - θ j)| ≤ 1 :=
            (mul_le_mul (adjMatrix_abs_le_one G i j) (Real.abs_cos_le_one _)
              (abs_nonneg (Real.cos (θ i - θ j))) zero_le_one).trans_eq (one_mul 1)
          rw [abs_mul, abs_mul, abs_mul, mul_assoc (_ * _)]
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (one_mul _)
      _ ≤ (1 / 2 : ℝ) * (2 * (Fintype.card V : ℝ) * ‖x‖ * ‖Hx‖) :=
          mul_le_mul_of_nonneg_left (sum_abs_sub_mul_abs_sub_le x Hx) (by norm_num)
      _ = (Fintype.card V : ℝ) * ‖x‖ * ‖Hx‖ := by ring
  by_cases hx0 : ‖Hx‖ = 0
  · rw [hx0]; positivity
  · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0))
    rwa [← sq]

/-- Global Lipschitz bound on `kuramotoRHS G` with explicit constant `Fintype.card V`. -/
theorem lipschitzWith_kuramotoRHS (G : SimpleGraph V) :
    LipschitzWith (Fintype.card V : ℝ≥0) (kuramotoRHS G) := by
  classical
  refine LipschitzWith.of_dist_le_mul fun θ φ ↦ ?_
  rw [dist_eq_norm]
  have hdiff : ∀ x ∈ (univ : Set (EuclideanSpace ℝ V)), DifferentiableAt ℝ (kuramotoRHS G) x :=
    fun x _ ↦ (hasFDerivAt_kuramotoRHS G x).differentiableAt
  have hbound : ∀ x ∈ (univ : Set (EuclideanSpace ℝ V)),
      ‖fderiv ℝ (kuramotoRHS G) x‖ ≤ (Fintype.card V : ℝ) := by
    intro x _
    rw [(hasFDerivAt_kuramotoRHS G x).fderiv]
    have hneg : -(kuramotoJacobian G x).toEuclideanLin.toContinuousLinearMap =
        TauCeti.hessianOperator (kuramotoEnergy G) x := by
      rw [hessianOperator_kuramotoEnergy_eq, kuramotoJacobian_eq_neg_kuramotoHessian]
      ext v i; simp
    rw [← norm_neg, hneg]
    exact norm_hessianOperator_kuramotoEnergy_le G x
  simpa [dist_eq_norm] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (mem_univ φ) (mem_univ θ)

/-- `kuramotoEnergy G` has `(Fintype.card V)`-Lipschitz gradient `-kuramotoRHS G`. -/
theorem hasLipschitzGrad_kuramotoEnergy (G : SimpleGraph V) :
    TauCeti.HasLipschitzGrad (Fintype.card V : ℝ) (kuramotoEnergy G) (-kuramotoRHS G) := by
  refine ⟨Nat.cast_nonneg _, fun θ ↦ ?_, fun θ φ ↦ ?_⟩
  · refine (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_kuramotoEnergy G θ)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    simpa [dist_eq_norm] using (lipschitzWith_kuramotoRHS G).norm_sub_le θ φ

/-- `kuramotoEnergy G` has `(2 * Fintype.card V)`-Lipschitz Hessian operator. -/
theorem hasLipschitzHessian_kuramotoEnergy (G : SimpleGraph V) :
    PaperLib.Optimization.HasLipschitzHessian (2 * (Fintype.card V : ℝ)) (kuramotoEnergy G) := by
  classical
  refine ⟨by positivity, (contDiff_kuramotoEnergy G).differentiable (by simp), ?_, fun θ φ ↦ ?_⟩
  · rw [show gradient (kuramotoEnergy G) = fun x ↦ -kuramotoRHS G x from
      funext fun x ↦ gradient_kuramotoEnergy_eq_neg_kuramotoRHS G x]
    exact ((contDiff_kuramotoRHS G).neg).differentiable (by simp)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    let Dx := (TauCeti.hessianOperator (kuramotoEnergy G) θ -
      TauCeti.hessianOperator (kuramotoEnergy G) φ) x
    have hinner : ‖Dx‖ ^ 2 ≤ 2 * (Fintype.card V : ℝ) * ‖θ - φ‖ * ‖x‖ * ‖Dx‖ := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x -
        TauCeti.hessianOperator (kuramotoEnergy G) φ x) Dx ≤ _
      rw [inner_sub_left, inner_hessianOperator_bilin, inner_hessianOperator_bilin, ← mul_sub,
        ← Finset.sum_sub_distrib]
      have hsub : (∑ i : V, (∑ j : V,
          G.adjMatrix ℝ i j * Real.cos (θ i - θ j) * (x i - x j) * (Dx i - Dx j) -
          ∑ j : V, G.adjMatrix ℝ i j * Real.cos (φ i - φ j) * (x i - x j) * (Dx i - Dx j))) =
          ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (Real.cos (θ i - θ j) - Real.cos (φ i - φ j)) *
            (x i - x j) * (Dx i - Dx j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      calc (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            G.adjMatrix ℝ i j * (Real.cos (θ i - θ j) - Real.cos (φ i - φ j)) *
              (x i - x j) * (Dx i - Dx j)
          ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
              |G.adjMatrix ℝ i j * (Real.cos (θ i - θ j) - Real.cos (φ i - φ j)) *
                (x i - x j) * (Dx i - Dx j)| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ le_abs_self _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (2 * ‖θ - φ‖) * (|x i - x j| * |Dx i - Dx j|) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
            have hcos : |Real.cos (θ i - θ j) - Real.cos (φ i - φ j)| ≤ 2 * ‖θ - φ‖ := by
              have h1 := Real.lipschitzWith_cos.dist_le_mul (θ i - θ j) (φ i - φ j)
              rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
              have hi := PiLp.norm_apply_le (θ - φ) i
              have hj := PiLp.norm_apply_le (θ - φ) j
              rw [PiLp.sub_apply, Real.norm_eq_abs] at hi hj
              have htri : |(θ i - θ j) - (φ i - φ j)| ≤ |θ i - φ i| + |θ j - φ j| := by
                simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
                  abs_sub (θ i - φ i) (θ j - φ j)
              linarith
            have hprod : |G.adjMatrix ℝ i j| * |Real.cos (θ i - θ j) - Real.cos (φ i - φ j)| ≤
                2 * ‖θ - φ‖ := by
              have := mul_le_mul (adjMatrix_abs_le_one G i j) hcos (abs_nonneg _) zero_le_one
              linarith
            rw [abs_mul, abs_mul, abs_mul, mul_assoc (_ * _)]
            exact mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = ‖θ - φ‖ * ∑ i : V, ∑ j : V, |x i - x j| * |Dx i - Dx j| := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ ‖θ - φ‖ * (2 * (Fintype.card V : ℝ) * ‖x‖ * ‖Dx‖) :=
            mul_le_mul_of_nonneg_left (sum_abs_sub_mul_abs_sub_le x Dx) (norm_nonneg _)
        _ = 2 * (Fintype.card V : ℝ) * ‖θ - φ‖ * ‖x‖ * ‖Dx‖ := by ring
    by_cases hdx : ‖Dx‖ = 0
    · rw [hdx]; positivity
    · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdx))
      rwa [← sq]

/-- On a connected graph `G`, `kuramotoEnergy G θ = 0` iff `θ` is fully synchronized modulo
`2π`. -/
theorem kuramotoEnergy_eq_zero_iff_isFullySynchronized (G : SimpleGraph V) (hG : G.Connected)
    (θ : EuclideanSpace ℝ V) :
    kuramotoEnergy G θ = 0 ↔ IsFullySynchronized θ := by
  classical
  constructor
  · intro hzero
    rw [kuramotoEnergy_def] at hzero
    have hsum : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (1 - Real.cos (θ i - θ j))) = 0 := by
      linarith
    have hterm_nn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j * (1 - Real.cos (θ i - θ j)) := fun i j ↦
      mul_nonneg (by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
        (sub_nonneg.mpr (Real.cos_le_one _))
    have hadj_eq : ∀ i j : V, G.Adj i j → (θ i : Real.Angle) = (θ j : Real.Angle) := by
      intro i j hij
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ hterm_nn k l).mp hsum i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn i k).mp hi j
        (Finset.mem_univ j)
      simp only [SimpleGraph.adjMatrix_apply, hij, ↓reduceIte, one_mul, sub_eq_zero] at hj
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ i - θ j)).mp hj.symm
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨k, by linarith⟩
    rw [isFullySynchronized_iff]
    intro i j
    obtain ⟨w⟩ := hG.preconnected i j
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
  · intro hsync
    rw [isFullySynchronized_iff_exists_int_mul] at hsync
    rw [kuramotoEnergy_def]
    have hzero : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (1 - Real.cos (θ i - θ j))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        obtain ⟨k, hk⟩ := hsync i j
        rw [hk, Real.cos_int_mul_two_pi, sub_self, mul_zero]
    rw [hzero, mul_zero]

/-- On a connected graph `G`, the global minimizers of `kuramotoEnergy G` are precisely the fully
synchronized configurations (`01_introduction.tex:106`). -/
theorem isMinOn_univ_kuramotoEnergy_iff_isFullySynchronized (G : SimpleGraph V)
    (hG : G.Connected) (θ : EuclideanSpace ℝ V) :
    IsMinOn (kuramotoEnergy G) Set.univ θ ↔ IsFullySynchronized θ := by
  rw [← kuramotoEnergy_eq_zero_iff_isFullySynchronized G hG θ]
  constructor
  · intro hmin
    have hle : kuramotoEnergy G θ ≤ kuramotoEnergy G 0 := hmin (Set.mem_univ 0)
    have h0 : kuramotoEnergy G 0 = 0 :=
      (kuramotoEnergy_eq_zero_iff_isFullySynchronized G hG 0).mpr
        ((isFullySynchronized_iff).mpr fun _ _ ↦ rfl)
    exact le_antisymm (hle.trans_eq h0) (kuramotoEnergy_nonneg G θ)
  · intro hzero φ _
    rw [hzero]
    exact kuramotoEnergy_nonneg G φ

end LipschitzAndMinimizers

/-! ### Graph-Isomorphism Invariance -/

section GraphIsomorphism

variable {V W : Type*} [Fintype V] [Fintype W]

private noncomputable def isoEquiv {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ W :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.toEquiv

private lemma isoEquiv_apply_map {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (θ : EuclideanSpace ℝ V) (i : V) :
    isoEquiv e θ (e i) = θ i := by
  change (Equiv.piCongrLeft' (fun _ ↦ ℝ) e.toEquiv θ.ofLp) (e i) = θ.ofLp i
  rw [Equiv.piCongrLeft'_apply]; exact congrArg θ.ofLp (e.symm_apply_apply i)

private lemma isoEquiv_apply {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (θ : EuclideanSpace ℝ V) (w : W) :
    isoEquiv e θ w = θ (e.symm w) := by
  rw [← isoEquiv_apply_map e θ (e.symm w), e.apply_symm_apply]

private lemma kuramotoEnergy_isoEquiv {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (θ : EuclideanSpace ℝ V) :
    kuramotoEnergy G' (isoEquiv e θ) = kuramotoEnergy G θ := by
  classical
  rw [kuramotoEnergy_def, kuramotoEnergy_def]
  congr 1
  refine Fintype.sum_equiv e.symm.toEquiv
    (fun w ↦ ∑ u : W, G'.adjMatrix ℝ w u * (1 - Real.cos (isoEquiv e θ w - isoEquiv e θ u)))
    (fun i ↦ ∑ j : V, G.adjMatrix ℝ i j * (1 - Real.cos (θ i - θ j))) fun w ↦ ?_
  refine Fintype.sum_equiv e.symm.toEquiv
    (fun u ↦ G'.adjMatrix ℝ w u * (1 - Real.cos (isoEquiv e θ w - isoEquiv e θ u)))
    (fun j ↦ G.adjMatrix ℝ (e.symm w) j * (1 - Real.cos (θ (e.symm w) - θ j))) fun u ↦ ?_
  simp [SimpleGraph.adjMatrix_apply, e.symm.map_adj_iff, isoEquiv_apply]

private lemma kuramotoRHS_isoEquiv {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (θ : EuclideanSpace ℝ V) :
    kuramotoRHS G' (isoEquiv e θ) = isoEquiv e (kuramotoRHS G θ) := by
  classical
  refine PiLp.ext fun w ↦ ?_
  obtain ⟨i, rfl⟩ := e.surjective w
  rw [isoEquiv_apply_map, kuramotoRHS_apply G' _ (e i), kuramotoRHS_apply G _ i]
  refine Fintype.sum_equiv e.symm.toEquiv
    (fun u ↦ G'.adjMatrix ℝ (e i) u * Real.sin (isoEquiv e θ u - isoEquiv e θ (e i)))
    (fun j ↦ G.adjMatrix ℝ i j * Real.sin (θ j - θ i)) fun u ↦ ?_
  have hadj : G'.adjMatrix ℝ (e i) u = G.adjMatrix ℝ i (e.symm u) := by
    have hiff : G'.Adj (e i) u ↔ G.Adj i (e.symm u) := by
      have h1 := e.map_adj_iff (v := i) (w := e.symm u)
      rwa [e.apply_symm_apply] at h1
    simp [SimpleGraph.adjMatrix_apply, hiff]
  rw [hadj, isoEquiv_apply, isoEquiv_apply_map]; rfl

/-- Graph isomorphisms preserve and reflect `IsSOSP`. -/
theorem Iso.isSOSP_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (θ : EuclideanSpace ℝ V) :
    IsSOSP G θ ↔ IsSOSP G' (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.toEquiv θ) := by
  let L := isoEquiv e
  change IsSOSP G θ ↔ IsSOSP G' (L θ)
  rw [isSOSP_def G θ, isSOSP_def G' (L θ)]
  have hcomp : kuramotoEnergy G = kuramotoEnergy G' ∘ L :=
    funext fun x ↦ (kuramotoEnergy_isoEquiv e x).symm
  have hgrad : gradient (kuramotoEnergy G) θ = L.symm (gradient (kuramotoEnergy G') (L θ)) := by
    rw [hcomp, TauCeti.gradient_comp_linearIsometryEquiv_right L]
  have hhess : ∀ x : EuclideanSpace ℝ V,
      TauCeti.hessianOperator (kuramotoEnergy G) θ x =
        L.symm (TauCeti.hessianOperator (kuramotoEnergy G') (L θ) (L x)) := by
    intro x
    have hf : fderiv ℝ (gradient (kuramotoEnergy G)) θ =
        (L.symm : EuclideanSpace ℝ W →L[ℝ] EuclideanSpace ℝ V) ∘L
          fderiv ℝ (gradient (kuramotoEnergy G')) (L θ) ∘L
            (L : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ W) := by
      have hfun : gradient (kuramotoEnergy G) = fun y ↦ (L.symm : _ →L[ℝ] _)
          (gradient (kuramotoEnergy G') ((L : _ →L[ℝ] _) y)) :=
        funext fun y ↦ by rw [hcomp, TauCeti.gradient_comp_linearIsometryEquiv_right L]; rfl
      rw [hfun]
      have hd₁ : DifferentiableAt ℝ (gradient (kuramotoEnergy G')) (L θ) :=
        (((contDiff_kuramotoEnergy G').contDiffAt (x := L θ)).gradient_right (m := 1)
          le_top).differentiableAt one_ne_zero
      exact ((L.symm.toContinuousLinearMap.hasFDerivAt.comp (L θ)
        hd₁.hasFDerivAt).comp θ L.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hf]; rfl
  constructor
  · rintro ⟨hg0, hpsd⟩
    refine ⟨(map_eq_zero_iff _ L.symm.injective).mp (hgrad.symm.trans hg0), fun y ↦ ?_⟩
    have hy := hpsd (L.symm y)
    rwa [hhess (L.symm y), L.apply_symm_apply, L.symm.inner_map_map] at hy
  · rintro ⟨hg0, hpsd⟩
    refine ⟨by rw [hgrad, hg0, map_zero], fun x ↦ ?_⟩
    rw [hhess x]
    have hinner :=
      L.symm.inner_map_map (TauCeti.hessianOperator (kuramotoEnergy G') (L θ) (L x)) (L x)
    rw [L.symm_apply_apply] at hinner
    rw [hinner]
    exact hpsd (L x)

/-- Graph isomorphisms preserve and reflect `IsSecondOrderGloballySynchronizing`. -/
theorem Iso.isSecondOrderGloballySynchronizing_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') :
    IsSecondOrderGloballySynchronizing G ↔ IsSecondOrderGloballySynchronizing G' := by
  let L := isoEquiv e
  rw [isSecondOrderGloballySynchronizing_def G, isSecondOrderGloballySynchronizing_def G']
  have hsync : ∀ θ : EuclideanSpace ℝ V, IsFullySynchronized (L θ) ↔ IsFullySynchronized θ := by
    intro θ
    rw [isFullySynchronized_iff, isFullySynchronized_iff]
    refine ⟨fun h i j ↦ ?_, fun h w₁ w₂ ↦ ?_⟩
    · simpa [L, isoEquiv_apply_map] using h (e i) (e j)
    · obtain ⟨i, rfl⟩ := e.surjective w₁
      obtain ⟨j, rfl⟩ := e.surjective w₂
      simpa [L, isoEquiv_apply_map] using h i j
  constructor
  · intro h φ hφ
    obtain ⟨θ, rfl⟩ := L.surjective φ
    exact (hsync θ).mpr (h θ ((Iso.isSOSP_iff e θ).mpr hφ))
  · intro h θ hθ
    exact (hsync θ).mp (h (L θ) ((Iso.isSOSP_iff e θ).mp hθ))

/-- Graph isomorphisms preserve and reflect `IsGloballySynchronizing`. -/
theorem Iso.isGloballySynchronizing_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') :
    IsGloballySynchronizing G ↔ IsGloballySynchronizing G' := by
  let L := isoEquiv e
  rw [isGloballySynchronizing_def, isGloballySynchronizing_def]
  have hsol : ∀ θ₀ γ,
      IsKuramotoSolution G' (L θ₀) (fun t ↦ L (γ t)) ↔ IsKuramotoSolution G θ₀ γ := by
    intro θ₀ γ
    rw [isKuramotoSolution_iff, isKuramotoSolution_iff]
    refine and_congr ⟨fun h ↦ L.injective h, fun h ↦ congrArg L h⟩ (forall_congr' fun t ↦ ?_)
    rw [kuramotoRHS_isoEquiv e (γ t)]
    refine ⟨fun h ↦ ?_, fun h ↦ L.hasFDerivAt.comp_hasDerivAt t h⟩
    have hc := L.symm.hasFDerivAt.comp_hasDerivAt t h
    have hfun : (L.symm ∘ fun s ↦ L (γ s)) = γ := funext fun s ↦ L.symm_apply_apply (γ s)
    have hval : (L.symm : EuclideanSpace ℝ W →L[ℝ] EuclideanSpace ℝ V)
        (isoEquiv e (kuramotoRHS G (γ t))) = kuramotoRHS G (γ t) :=
      L.symm_apply_apply (kuramotoRHS G (γ t))
    simpa only [hfun, hval] using hc
  have hlim : ∀ γ : ℝ → EuclideanSpace ℝ V,
      (∀ w₁ w₂ : W,
        Tendsto (fun t ↦ ((L (γ t) w₁ - L (γ t) w₂ : ℝ) : Real.Angle)) atTop (𝓝 0)) ↔
      (∀ i j : V, Tendsto (fun t ↦ ((γ t i - γ t j : ℝ) : Real.Angle)) atTop (𝓝 0)) := fun γ ↦
    ⟨fun h i j ↦ by simpa only [L, isoEquiv_apply_map] using h (e i) (e j), fun h w₁ w₂ ↦ by
      obtain ⟨i, rfl⟩ := e.surjective w₁; obtain ⟨j, rfl⟩ := e.surjective w₂
      simpa only [L, isoEquiv_apply_map] using h i j⟩
  have hpre : L ⁻¹' {φ₀ : EuclideanSpace ℝ W | ¬ ∀ φ : ℝ → EuclideanSpace ℝ W,
      IsKuramotoSolution G' φ₀ φ → ∀ w₁ w₂ : W,
        Tendsto (fun t ↦ ((φ t w₁ - φ t w₂ : ℝ) : Real.Angle)) atTop (𝓝 0)} =
      {θ₀ : EuclideanSpace ℝ V | ¬ ∀ γ : ℝ → EuclideanSpace ℝ V,
        IsKuramotoSolution G θ₀ γ → ∀ i j : V,
          Tendsto (fun t ↦ ((γ t i - γ t j : ℝ) : Real.Angle)) atTop (𝓝 0)} := by
    ext θ₀
    simp only [mem_preimage, mem_ofPred_eq, not_iff_not]
    refine ⟨fun h γ hγ ↦ (hlim γ).mp (h (fun t ↦ L (γ t)) ((hsol θ₀ γ).mpr hγ)), fun h φ hφ ↦ ?_⟩
    have hfun : (fun t ↦ L (L.symm (φ t))) = φ := funext fun t ↦ L.apply_symm_apply (φ t)
    have hγ : IsKuramotoSolution G θ₀ (fun t ↦ L.symm (φ t)) :=
      (hsol θ₀ (fun t ↦ L.symm (φ t))).mp (by rwa [hfun])
    have hres := (hlim (fun t ↦ L.symm (φ t))).mpr (h _ hγ)
    have hL : ∀ t, L (L.symm (φ t)) = φ t := fun t ↦ L.apply_symm_apply (φ t)
    simp_rw [hL] at hres; exact hres
  have hmeas := L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding
    {φ₀ : EuclideanSpace ℝ W | ¬ ∀ φ : ℝ → EuclideanSpace ℝ W,
      IsKuramotoSolution G' φ₀ φ → ∀ w₁ w₂ : W,
        Tendsto (fun t ↦ ((φ t w₁ - φ t w₂ : ℝ) : Real.Angle)) atTop (𝓝 0)}
  rw [← hpre, hmeas]

end GraphIsomorphism

end Papers.arxiv_2511_12646
