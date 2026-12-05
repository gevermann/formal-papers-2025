module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Werner, Ning Wan, Agnieszka Miedlar,
   "nlKrylov: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods",
   arXiv:2511.14713, https://arxiv.org/abs/2511.14713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14713.SingularConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Analytical Benchmark Examples for `nlKrylov` Methods

Formalizes the concrete nonlinear root-finding and eigenvalue benchmark problems from Werner, Wan,
and Międlar (`arXiv:2511.14713`), establishing their exact Fréchet derivatives, Jacobian symmetry,
and singularity/regularity properties unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_14713.smallSingularFun`, `Papers.arxiv_2511_14713.smallSingularJac`,
  `Papers.arxiv_2511_14713.smallSingularHess0`,
  `Papers.arxiv_2511_14713.smallSingular_projN_hess0_phi_ne_zero`: 2D singular root-finding
  benchmark (`\eqref{eq:smallsingular}`), its exact Jacobian and Hessian at $x^* = 0$, the
  decomposition $\mathbb{R}^2 = \mathcal{N} \oplus \mathcal{X}$ with $\dim(\mathcal{N}) = 1$, and
  the nondegeneracy condition $P_{\mathcal{N}} H_f(0)(\phi, \phi) = (0, 2)^T \neq 0$.
- `Papers.arxiv_2511_14713.bratuFun`, `Papers.arxiv_2511_14713.bratuJac`,
  `Papers.arxiv_2511_14713.hasFDerivAt_bratuFun`,
  `Papers.arxiv_2511_14713.bratuJac_isSymm`: discrete 2D Bratu problem (`\eqref{eq:bratu}`),
  its exact Fréchet derivative, and Jacobian symmetry when $L$ is symmetric.
- `Papers.arxiv_2511_14713.nareFun`, `Papers.arxiv_2511_14713.nareDeriv`,
  `Papers.arxiv_2511_14713.nareFun_add_sub_sub_nareDeriv`,
  `Papers.arxiv_2511_14713.hasFDerivAt_nareFun`: non-symmetric algebraic Riccati equation
  (`\eqref{eq:nare}`), exact quadratic Taylor remainder, and Fréchet derivative.
- `Papers.arxiv_2511_14713.nepPencil`, `Papers.arxiv_2511_14713.nepAugmentedFun`,
  `Papers.arxiv_2511_14713.nepAugmentedDeriv`,
  `Papers.arxiv_2511_14713.hasFDerivAt_nepAugmentedFun`: delay nonlinear eigenvalue problem
  (`\eqref{eq:NEP}`, `\eqref{eq:neproot}`) and its augmented Fréchet derivative.
- `Papers.arxiv_2511_14713.nepvOrthConstraint`, `Papers.arxiv_2511_14713.nepvLinConstraint`,
  `Papers.arxiv_2511_14713.nepvOrthConstraintDeriv_mul_skewSymm`,
  `Papers.arxiv_2511_14713.nepvOrthRootFun_exp_skewSymm`,
  `Papers.arxiv_2511_14713.nepvLinConstraintDeriv_mul_eq_zero_iff`: nonlinear eigenvector
  problem (`\eqref{eq:nepv}`, `\eqref{eq:nepvroot}`, `\eqref{eq:nepvrootnormal}`), Fréchet
  derivatives of orthogonality vs. linear normalization, and the orthogonal-invariance
  singularity vs. linear-normalization regularity phenomenon.

## Source correspondence

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`):

- Section 5.2 (`\eqref{eq:smallsingular}`): `smallSingularFun`,
  `smallSingularJac`, `smallSingularHess0`, `smallSingularNullspace`, `smallSingularRange`,
  `smallSingularProjN`, `smallSingular_projN_hess0_phi_ne_zero`.
- Section 7.3 (`\label{sec:bratu}`, `\eqref{eq:bratu}`): `bratuFun`, `bratuJac`,
  `hasFDerivAt_bratuFun`, `bratuJac_isSymm`.
- Section 7.4 (`\eqref{eq:nare}`): `nareFun`, `nareDeriv`,
  `nareFun_add_sub_sub_nareDeriv`, `hasFDerivAt_nareFun`.
- Appendix C.1 (`\label{sec:nep}`, `\eqref{eq:NEP}`, `\eqref{eq:neproot}`): `nepPencil`,
  `nepPencilDeriv`, `nepAugmentedFun`, `nepAugmentedDeriv`, `hasFDerivAt_nepAugmentedFun`.
- Appendix C.2 (`\label{sec:nepv}`, `\eqref{eq:nepv}`, `\eqref{eq:nepvroot}`,
  `\eqref{eq:nepvrootnormal}`): `nepvOrthConstraint`, `nepvLinConstraint`,
  `nepvOrthRootFun`, `nepvLinRootFun`, `nepvOrthConstraintDeriv_mul_skewSymm`,
  `nepvOrthRootFun_exp_skewSymm`, `nepvLinConstraintDeriv_mul_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14713

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section Helpers

private noncomputable def euclideanCoordCLM {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

@[simp]
private lemma euclideanCoordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanCoordCLM i x = x.ofLp i := rfl

private lemma hasFDerivAt_euclideanCoord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) (euclideanCoordCLM i) x :=
  (euclideanCoordCLM i).hasFDerivAt

private lemma hasFDerivAt_of_euclideanCoords {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (g' : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hg : ∀ i : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (f y).ofLp i) (g' i) x)
    (hA : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)), g' i v = ∑ j : Fin n, A i j * v.ofLp j) :
    HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (f y).ofLp)
      (ContinuousLinearMap.pi g') x := hasFDerivAt_pi.2 hg
  have hcomp : HasFDerivAt f
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi g')) x :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  refine HasFDerivAt.congr_fderiv hcomp (ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_)
  rw [Matrix.toEuclideanCLM_apply_apply]
  exact hA i v

end Helpers

/-! ### 1. 2D Singular Root-Finding Benchmark (`\eqref{eq:smallsingular}`) -/

section SmallSingular

/-- The 2D singular root-finding test function from `\eqref{eq:smallsingular}` (`[DecKK1983]`):
$f(x_1, x_2) = (x_1 + x_2^2,\ \frac{3}{2} x_1 x_2 + x_2^2 + x_2^3)^T$. -/
noncomputable def smallSingularFun (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0 + (x.ofLp 1) ^ 2,
    (3 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1 + (x.ofLp 1) ^ 2 + (x.ofLp 1) ^ 3]

/-- Definitional expansion of `smallSingularFun`. -/
theorem smallSingularFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    smallSingularFun x =
      WithLp.toLp 2 ![x.ofLp 0 + (x.ofLp 1) ^ 2,
        (3 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1 + (x.ofLp 1) ^ 2 + (x.ofLp 1) ^ 3] := rfl

/-- First coordinate of `smallSingularFun`. -/
@[simp]
theorem smallSingularFun_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (smallSingularFun x).ofLp 0 = x.ofLp 0 + (x.ofLp 1) ^ 2 := rfl

/-- Second coordinate of `smallSingularFun`. -/
@[simp]
theorem smallSingularFun_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (smallSingularFun x).ofLp 1 =
      (3 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1 + (x.ofLp 1) ^ 2 + (x.ofLp 1) ^ 3 := rfl

/-- The origin $x^* = [0, 0]^T$ is a root of `smallSingularFun`. -/
@[simp]
theorem smallSingularFun_zero : smallSingularFun 0 = 0 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp

/-- Exact Jacobian matrix $J_f(x_1, x_2)$ of `smallSingularFun`:
$\begin{pmatrix} 1 & 2x_2 \\ \frac{3}{2}x_2 & \frac{3}{2}x_1 + 2x_2 + 3x_2^2 \end{pmatrix}$. -/
noncomputable def smallSingularJac (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 2 * x.ofLp 1;
     (3 / 2 : ℝ) * x.ofLp 1, (3 / 2 : ℝ) * x.ofLp 0 + 2 * x.ofLp 1 + 3 * (x.ofLp 1) ^ 2]

/-- Definitional expansion of `smallSingularJac`. -/
theorem smallSingularJac_def (x : EuclideanSpace ℝ (Fin 2)) :
    smallSingularJac x =
      !![1, 2 * x.ofLp 1;
         (3 / 2 : ℝ) * x.ofLp 1,
           (3 / 2 : ℝ) * x.ofLp 0 + 2 * x.ofLp 1 + 3 * (x.ofLp 1) ^ 2] := rfl

/-- Jacobian of `smallSingularFun` evaluated at the origin: $\mathrm{diag}(1, 0)$. -/
theorem smallSingularJac_zero : smallSingularJac 0 = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smallSingularJac]

/-- Fréchet differentiability of `smallSingularFun` at every $x \in \mathbb{R}^2$ with
derivative `Matrix.toEuclideanCLM (smallSingularJac x)`. -/
theorem hasFDerivAt_smallSingularFun (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt smallSingularFun (Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac x)) x := by
  have hx0 := hasFDerivAt_euclideanCoord (0 : Fin 2) x
  have hx1 := hasFDerivAt_euclideanCoord (1 : Fin 2) x
  have hsq := hx1.pow 2
  have hcube := hx1.pow 3
  have hmul := (hx0.const_mul (3 / 2 : ℝ)).mul hx1
  refine hasFDerivAt_of_euclideanCoords
    ![euclideanCoordCLM 0 + ((2 : ℕ) • (x.ofLp 1) ^ (2 - 1)) • euclideanCoordCLM 1,
      (((3 / 2 : ℝ) * x.ofLp 0) • euclideanCoordCLM 1 +
        (x.ofLp 1) • ((3 / 2 : ℝ) • euclideanCoordCLM 0)) +
      ((2 : ℕ) • (x.ofLp 1) ^ (2 - 1)) • euclideanCoordCLM 1 +
      ((3 : ℕ) • (x.ofLp 1) ^ (3 - 1)) • euclideanCoordCLM 1]
    (fun i ↦ ?_) (fun i v ↦ ?_)
  · fin_cases i
    · exact hx0.add hsq
    · exact (hmul.add hsq).add hcube
  · fin_cases i <;> simp [smallSingularJac, Fin.sum_univ_two]
    ring

/-- Linearized Jacobian directional derivative matrix $D J_f(0)[u]$. -/
noncomputable def smallSingularJacDeriv0 (u : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 2 * u.ofLp 1;
     (3 / 2 : ℝ) * u.ofLp 1, (3 / 2 : ℝ) * u.ofLp 0 + 2 * u.ofLp 1]

/-- Symmetric bilinear Hessian $H_f(0) : \mathbb{R}^2 \to_L \mathbb{R}^2 \to_L \mathbb{R}^2$
of `smallSingularFun` at the origin $x^* = 0$:
$H_f(0)(u, v) = (2 u_2 v_2,\ \frac{3}{2}(u_1 v_2 + u_2 v_1) + 2 u_2 v_2)^T$. -/
noncomputable def smallSingularHess0 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJacDeriv0 u)
      map_add' := fun u v ↦ by
        have hmat : smallSingularJacDeriv0 (u + v) =
            smallSingularJacDeriv0 u + smallSingularJacDeriv0 v := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [smallSingularJacDeriv0, Matrix.add_apply] <;> ring
        rw [hmat, map_add]
      map_smul' := fun r u ↦ by
        have hmat : smallSingularJacDeriv0 (r • u) = r • smallSingularJacDeriv0 u := by
          change !![0, 2 * (r * u.ofLp 1);
            (3 / 2 : ℝ) * (r * u.ofLp 1),
              (3 / 2 : ℝ) * (r * u.ofLp 0) + 2 * (r * u.ofLp 1)] =
            r • smallSingularJacDeriv0 u
          ext i j
          fin_cases i <;> fin_cases j <;> simp [smallSingularJacDeriv0] <;> ring
        rw [hmat, map_smul, RingHom.id_apply] }

/-- Coordinate formula for `smallSingularHess0 u v`. -/
@[simp]
theorem smallSingularHess0_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    smallSingularHess0 u v =
      WithLp.toLp 2 ![2 * u.ofLp 1 * v.ofLp 1,
        (3 / 2 : ℝ) * (u.ofLp 0 * v.ofLp 1 + u.ofLp 1 * v.ofLp 0) +
          2 * u.ofLp 1 * v.ofLp 1] := by
  refine PiLp.ext fun i ↦ ?_
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJacDeriv0 u) v).ofLp i = _
  rw [Matrix.toEuclideanCLM_apply_apply]
  fin_cases i
  · simp [smallSingularJacDeriv0, Fin.sum_univ_two]
  · simp [smallSingularJacDeriv0, Fin.sum_univ_two]
    ring

/-- Symmetry of the Hessian bilinear form $H_f(0)(u, v) = H_f(0)(v, u)$. -/
theorem smallSingularHess0_symm (u v : EuclideanSpace ℝ (Fin 2)) :
    smallSingularHess0 u v = smallSingularHess0 v u := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp
    ring
  · simp
    ring

/-- Fréchet differentiability of $x \mapsto J_f(x)$ at $x^* = 0$ with derivative
`smallSingularHess0`. -/
theorem hasFDerivAt_smallSingularJac_zero :
    HasFDerivAt (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac x))
      smallSingularHess0 0 := by
  let toCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M
        map_add' := fun M₁ M₂ ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) M₁ M₂
        map_smul' := fun r M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) r M }
  let toMat : (Fin 2 × Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v i j ↦ v (i, j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let dEntries : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun p ↦
    match p.1, p.2 with
    | 0, 0 => 0
    | 0, 1 => (2 : ℝ) • euclideanCoordCLM 1
    | 1, 0 => (3 / 2 : ℝ) • euclideanCoordCLM 1
    | 1, 1 => (3 / 2 : ℝ) • euclideanCoordCLM 0 + (2 : ℝ) • euclideanCoordCLM 1
  have hentries : HasFDerivAt (fun x (p : Fin 2 × Fin 2) ↦ smallSingularJac x p.1 p.2)
      (ContinuousLinearMap.pi dEntries) 0 := by
    refine hasFDerivAt_pi.2 fun ⟨i, j⟩ ↦ ?_
    have hx0 := hasFDerivAt_euclideanCoord (0 : Fin 2) 0
    have hx1 := hasFDerivAt_euclideanCoord (1 : Fin 2) 0
    have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 1) ^ 2) 0 0 :=
      (hx1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
    fin_cases i <;> fin_cases j
    · dsimp only
      exact hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    · dsimp only
      exact hx1.const_mul (2 : ℝ)
    · dsimp only
      exact hx1.const_mul (3 / 2 : ℝ)
    · dsimp only
      refine HasFDerivAt.congr_fderiv
        (((hx0.const_mul (3 / 2 : ℝ)).add (hx1.const_mul (2 : ℝ))).add
          (hsq0.const_mul (3 : ℝ))) (ContinuousLinearMap.ext fun u ↦ ?_)
      simp [dEntries]
  have hjac : HasFDerivAt smallSingularJac
      (toMat.comp (ContinuousLinearMap.pi dEntries)) 0 :=
    toMat.hasFDerivAt.comp 0 hentries
  refine HasFDerivAt.congr_fderiv (toCLM.hasFDerivAt.comp 0 hjac)
    (ContinuousLinearMap.ext fun u ↦ congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)) ?_)
  ext i j
  change dEntries (i, j) u = smallSingularJacDeriv0 u i j
  fin_cases i <;> fin_cases j <;> simp [dEntries, smallSingularJacDeriv0]

/-- Null eigenvector $\phi = [0, 1]^T$ spanning $\mathcal{N} = \ker J_f(0)$. -/
noncomputable def smallSingularPhi : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- Range basis vector $e_1 = [1, 0]^T$ spanning $\mathcal{X} = \mathrm{ran}\, J_f(0)$. -/
noncomputable def smallSingularE1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Null space $\mathcal{N} = \ker J_f(0)$ of the Jacobian at $x^* = 0$. -/
noncomputable def smallSingularNullspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac 0) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

/-- Range $\mathcal{X} = \mathrm{ran}\, J_f(0)$ of the Jacobian at $x^* = 0$. -/
noncomputable def smallSingularRange : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac 0) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

private lemma smallSingularJac0_apply_coords (v : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac 0) v).ofLp 0 = v.ofLp 0 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac 0) v).ofLp 1 = 0 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [smallSingularJac_zero, Fin.sum_univ_two]

private lemma mem_smallSingularNullspace_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ smallSingularNullspace ↔ v.ofLp 0 = 0 := by
  rw [smallSingularNullspace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  obtain ⟨h0, h1⟩ := smallSingularJac0_apply_coords v
  constructor
  · intro hv
    rw [← h0, hv, PiLp.zero_apply]
  · intro hv0
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · exact h0.trans hv0
    · exact h1

private lemma mem_smallSingularRange_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ smallSingularRange ↔ v.ofLp 1 = 0 := by
  rw [smallSingularRange, LinearMap.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    exact (smallSingularJac0_apply_coords u).2
  · intro hv1
    refine ⟨v, PiLp.ext fun i ↦ ?_⟩
    obtain ⟨h0, h1⟩ := smallSingularJac0_apply_coords v
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac 0) v).ofLp i = v.ofLp i
    fin_cases i
    · exact h0
    · exact h1.trans hv1.symm

/-- $\mathcal{N} = \ker J_f(0) = \mathrm{span}\{\phi\}$ with $\phi = [0, 1]^T$. -/
theorem smallSingularNullspace_eq_span :
    smallSingularNullspace = Submodule.span ℝ {smallSingularPhi} := by
  ext v
  rw [mem_smallSingularNullspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv0
    refine ⟨v.ofLp 1, PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [smallSingularPhi, hv0]
  · rintro ⟨a, rfl⟩
    simp [smallSingularPhi]

/-- $\dim(\mathcal{N}) = 1$. -/
theorem smallSingularNullspace_finrank :
    Module.finrank ℝ smallSingularNullspace = 1 := by
  rw [smallSingularNullspace_eq_span]
  refine finrank_span_singleton ?_
  intro h
  have h1 : smallSingularPhi.ofLp 1 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 :=
    congrArg (fun z ↦ z.ofLp 1) h
  simp [smallSingularPhi] at h1

/-- $\mathcal{X} = \mathrm{ran}\, J_f(0) = \mathrm{span}\{[1, 0]^T\}$. -/
theorem smallSingularRange_eq_span :
    smallSingularRange = Submodule.span ℝ {smallSingularE1} := by
  ext v
  rw [mem_smallSingularRange_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv1
    refine ⟨v.ofLp 0, PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [smallSingularE1, hv1]
  · rintro ⟨a, rfl⟩
    simp [smallSingularE1]

/-- Direct-sum splitting $\mathbb{R}^2 = \mathcal{N} \oplus \mathcal{X}$. -/
theorem smallSingular_isCompl : IsCompl smallSingularNullspace smallSingularRange := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro v hv
    rcases Submodule.mem_inf.1 hv with ⟨hN, hX⟩
    rw [mem_smallSingularNullspace_iff] at hN
    rw [mem_smallSingularRange_iff] at hX
    rw [Submodule.mem_bot]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [hN, hX]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let vN : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, v.ofLp 1]
    let vX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v.ofLp 0, 0]
    have hvN : vN ∈ smallSingularNullspace := by
      rw [mem_smallSingularNullspace_iff]; simp [vN]
    have hvX : vX ∈ smallSingularRange := by
      rw [mem_smallSingularRange_iff]; simp [vX]
    have hsum : vN + vX = v := by
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;> simp [vN, vX]
    rw [← hsum]
    exact Submodule.add_mem_sup hvN hvX

/-- Projection $P_{\mathcal{N}}$ onto $\mathcal{N}$ parallel to $\mathcal{X}$, mapping
$(v_1, v_2)^T \mapsto (0, v_2)^T$. -/
noncomputable def smallSingularProjN :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![0, v.ofLp 1]
  map_add' u v := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp
  map_smul' r v := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp

/-- Explicit coordinate formula $P_{\mathcal{N}}(v_1, v_2)^T = (0, v_2)^T$. -/
@[simp]
theorem smallSingularProjN_apply (v : EuclideanSpace ℝ (Fin 2)) :
    smallSingularProjN v = WithLp.toLp 2 ![0, v.ofLp 1] := rfl

/-- The image of `smallSingularProjN` lies in $\mathcal{N}$. -/
theorem smallSingularProjN_mem_nullspace (v : EuclideanSpace ℝ (Fin 2)) :
    smallSingularProjN v ∈ smallSingularNullspace := by
  rw [mem_smallSingularNullspace_iff]
  simp

/-- `smallSingularProjN` acts as the identity on $\mathcal{N}$. -/
theorem smallSingularProjN_eq_self_of_mem_nullspace {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ smallSingularNullspace) :
    smallSingularProjN v = v := by
  rw [mem_smallSingularNullspace_iff] at hv
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [hv]

/-- `smallSingularProjN` vanishes on $\mathcal{X}$. -/
theorem smallSingularProjN_eq_zero_of_mem_range {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ smallSingularRange) :
    smallSingularProjN v = 0 := by
  rw [mem_smallSingularRange_iff] at hv
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [hv]

/-- Complementary component $v - P_{\mathcal{N}} v$ lies in $\mathcal{X}$. -/
theorem sub_smallSingularProjN_mem_range (v : EuclideanSpace ℝ (Fin 2)) :
    v - smallSingularProjN v ∈ smallSingularRange := by
  rw [mem_smallSingularRange_iff]
  simp

/-- Verification of Assumption 2 for `\eqref{eq:smallsingular}`:
$P_{\mathcal{N}} H_f(0)(\phi, \phi) = (0, 2)^T \neq 0$. -/
theorem smallSingular_projN_hess0_phi_eq :
    smallSingularProjN (smallSingularHess0 smallSingularPhi smallSingularPhi) =
      WithLp.toLp 2 ![0, 2] := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [smallSingularPhi]

/-- Non-vanishing $P_{\mathcal{N}} H_f(0)(\phi, \phi) \neq 0$ for `\eqref{eq:smallsingular}`. -/
theorem smallSingular_projN_hess0_phi_ne_zero :
    smallSingularProjN (smallSingularHess0 smallSingularPhi smallSingularPhi) ≠ 0 := by
  rw [smallSingular_projN_hess0_phi_eq]
  intro h
  have h1 : (WithLp.toLp 2 ![0, 2] : EuclideanSpace ℝ (Fin 2)).ofLp 1 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 := congrArg (fun z ↦ z.ofLp 1) h
  norm_num at h1

/-- Complete non-vacuity witness for Assumption 2 and Theorem 2: the 2D singular benchmark
`\eqref{eq:smallsingular}` satisfies every
hypothesis of `IsSingularRootAssumptions` at $x^* = 0$ with null vector $\phi = [0, 1]^T$. -/
theorem smallSingular_isSingularRootAssumptions :
    IsSingularRootAssumptions smallSingularFun smallSingularJac smallSingularHess0 0
      smallSingularPhi where
  root := smallSingularFun_zero
  nullVec_ne_zero := by
    intro h
    have h1 : smallSingularPhi.ofLp 1 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 :=
      congrArg (fun z ↦ z.ofLp 1) h
    simp [smallSingularPhi] at h1
  ker_eq_span := smallSingularNullspace_eq_span
  compl_ker_range := smallSingular_isCompl
  twice_lipschitz_diff := by
    let E11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 1
    let L_H : ℝ := 3 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) E11‖ + 1
    refine ⟨1, zero_lt_one, L_H, by dsimp only [L_H]; positivity,
      fun y _ ↦ hasFDerivAt_smallSingularFun y,
      hasFDerivAt_smallSingularJac_zero, fun y _ ↦ ?_⟩
    have hmat : smallSingularJac y - smallSingularJac 0 - smallSingularJacDeriv0 (y - 0) =
        (3 * (y.ofLp 1) ^ 2) • E11 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [smallSingularJac, smallSingularJacDeriv0, E11, Matrix.single]
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac y) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac 0) - smallSingularHess0 (y - 0) =
        (3 * (y.ofLp 1) ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) E11 := by
      have h1 : smallSingularHess0 (y - 0) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJacDeriv0 (y - 0)) := by
        ext v i
        fin_cases i <;> simp [smallSingularHess0, smallSingularJacDeriv0]
      rw [h1, ← map_sub, ← map_sub, hmat, map_smul]
    rw [hclm, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_pow, sub_zero]
    have hy1 : |y.ofLp 1| ≤ ‖y‖ := PiLp.norm_apply_le y 1
    calc 3 * |y.ofLp 1| ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) E11‖
        ≤ 3 * ‖y‖ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) E11‖ := by gcongr
      _ = (3 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) E11‖) * ‖y‖ ^ 2 := by ring
      _ ≤ L_H * ‖y‖ ^ 2 := by
          have : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
          dsimp only [L_H]
          nlinarith
  nondegenerate := by
    let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (smallSingularJac 0)
    have hproj_eq : ∀ v, nullProj Jstar smallSingular_isCompl v = smallSingularProjN v := by
      intro v
      have hdecomp : v = smallSingularProjN v + (v - smallSingularProjN v) := by abel
      conv_lhs => rw [hdecomp, map_add]
      rw [nullProj_apply_of_mem_nullSpace Jstar smallSingular_isCompl
            (smallSingularProjN_mem_nullspace v),
          nullProj_apply_of_mem_rangeSpace Jstar smallSingular_isCompl
            (sub_smallSingularProjN_mem_range v),
          add_zero]
    rw [hproj_eq]
    exact smallSingular_projN_hess0_phi_ne_zero

end SmallSingular

/-! ### 2. Discrete Symmetric Bratu Problem (`\eqref{eq:bratu}`) -/

section Bratu

/-- Discretized Bratu nonlinear residual $f_{\mathrm{Bratu}}(x) = L x - h^2 \lambda \exp(x)$
from `\eqref{eq:bratu}`. -/
noncomputable def bratuFun {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  L.toEuclideanLin x - (h ^ 2 * lam) • WithLp.toLp 2 (fun i ↦ Real.exp (x.ofLp i))

/-- Definitional expansion of `bratuFun`. -/
theorem bratuFun_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    bratuFun L h lam x =
      L.toEuclideanLin x - (h ^ 2 * lam) • WithLp.toLp 2 (fun i ↦ Real.exp (x.ofLp i)) := rfl

/-- Coordinate evaluation of `bratuFun`. -/
@[simp]
theorem bratuFun_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (bratuFun L h lam x).ofLp i =
      (∑ j : Fin n, L i j * x.ofLp j) - h ^ 2 * lam * Real.exp (x.ofLp i) := by
  simp [bratuFun, Matrix.mulVec, dotProduct]

/-- Exact Jacobian matrix $J_{\mathrm{Bratu}}(x) = L - \mathrm{diag}(h^2 \lambda \exp(x))$
from Section 7.3. -/
noncomputable def bratuJac {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  L - Matrix.diagonal (fun i ↦ h ^ 2 * lam * Real.exp (x.ofLp i))

/-- Definitional expansion of `bratuJac`. -/
theorem bratuJac_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    bratuJac L h lam x =
      L - Matrix.diagonal (fun i ↦ h ^ 2 * lam * Real.exp (x.ofLp i)) := rfl

/-- Hadamard-product action $J_{\mathrm{Bratu}}(x) \Delta x =
L \Delta x - h^2 \lambda (\exp(x) \odot \Delta x)$. -/
theorem bratuJac_mul_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (x dx : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (bratuJac L h lam x) dx).ofLp i =
      (L.toEuclideanLin dx).ofLp i - h ^ 2 * lam * (Real.exp (x.ofLp i) * dx.ofLp i) := by
  rw [Matrix.toEuclideanCLM_apply_apply]
  have h1 : (∑ j : Fin n, bratuJac L h lam x i j * dx.ofLp j) =
      (∑ j : Fin n, L i j * dx.ofLp j) - h ^ 2 * lam * (Real.exp (x.ofLp i) * dx.ofLp i) := by
    simp only [bratuJac, Matrix.sub_apply, Matrix.diagonal_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_assoc]
  rw [h1]
  rfl

/-- Fréchet differentiability of `bratuFun L h lam` at every $x \in \mathbb{R}^n$ with
Jacobian `bratuJac L h lam x`. -/
theorem hasFDerivAt_bratuFun {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (bratuFun L h lam) (Matrix.toEuclideanCLM (𝕜 := ℝ) (bratuJac L h lam x)) x := by
  refine hasFDerivAt_of_euclideanCoords
    (fun i ↦ (∑ j : Fin n, L i j • euclideanCoordCLM j) -
      (h ^ 2 * lam) • (Real.exp (x.ofLp i) • euclideanCoordCLM i))
    (fun i ↦ ?_) (fun i dx ↦ ?_)
  · have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, L i j * y.ofLp j)
        (∑ j : Fin n, L i j • euclideanCoordCLM j) x :=
      (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        (hasFDerivAt_euclideanCoord j x).const_mul (L i j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp)
    have hexp : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ h ^ 2 * lam * Real.exp (y.ofLp i))
        ((h ^ 2 * lam) • (Real.exp (x.ofLp i) • euclideanCoordCLM i)) x :=
      ((hasFDerivAt_euclideanCoord i x).exp).const_mul (h ^ 2 * lam)
    exact hlin.sub hexp
  · simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      euclideanCoordCLM_apply, smul_eq_mul, bratuJac, Matrix.sub_apply, Matrix.diagonal_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring

/-- Symmetry of the Bratu Jacobian $J_{\mathrm{Bratu}}(x)^T = J_{\mathrm{Bratu}}(x)$ whenever
$L$ is symmetric. -/
theorem bratuJac_isSymm {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsSymm)
    (h lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (bratuJac L h lam x).IsSymm := by
  rw [Matrix.IsSymm, bratuJac, Matrix.transpose_sub, hL, Matrix.diagonal_transpose]

end Bratu

/-! ### 3. Non-symmetric Algebraic Riccati Equation (`\eqref{eq:nare}`) -/

section NARE

/-- Non-symmetric algebraic Riccati operator $\mathcal{R}(X) = F G^T + A X + X B - X P Q^T X$
from `\eqref{eq:nare}`. -/
def nareFun {n p r s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin p) (Fin p) ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin p) (Fin r) ℝ)
    (P : Matrix (Fin p) (Fin s) ℝ) (Q : Matrix (Fin n) (Fin s) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  F * Gᵀ + A * X + X * B - X * P * Qᵀ * X

/-- Definitional expansion of `nareFun`. -/
theorem nareFun_def {n p r s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin p) (Fin p) ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin p) (Fin r) ℝ)
    (P : Matrix (Fin p) (Fin s) ℝ) (Q : Matrix (Fin n) (Fin s) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    nareFun A B F G P Q X = F * Gᵀ + A * X + X * B - X * P * Qᵀ * X := rfl

/-- Fréchet derivative $L_{\mathcal{R}}(X, \Delta X) =
A \Delta X + \Delta X B - (\Delta X P Q^T X + X P Q^T \Delta X)$ from Section 7.4. -/
noncomputable def nareDeriv {n p s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin p) (Fin s) ℝ)
    (Q : Matrix (Fin n) (Fin s) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dX ↦ A * dX + dX * B - (dX * P * Qᵀ * X + X * P * Qᵀ * dX)
      map_add' := fun dX₁ dX₂ ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun c dX ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub] }

/-- Evaluation formula for `nareDeriv`. -/
@[simp]
theorem nareDeriv_apply {n p s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin p) (Fin s) ℝ)
    (Q : Matrix (Fin n) (Fin s) ℝ) (X dX : Matrix (Fin n) (Fin p) ℝ) :
    nareDeriv A B P Q X dX = A * dX + dX * B - (dX * P * Qᵀ * X + X * P * Qᵀ * dX) := rfl

/-- Exact quadratic expansion $\mathcal{R}(X + \Delta X) - \mathcal{R}(X) -
L_{\mathcal{R}}(X, \Delta X) = -\Delta X P Q^T \Delta X$. -/
theorem nareFun_add_sub_sub_nareDeriv {n p r s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (F : Matrix (Fin n) (Fin r) ℝ)
    (G : Matrix (Fin p) (Fin r) ℝ) (P : Matrix (Fin p) (Fin s) ℝ)
    (Q : Matrix (Fin n) (Fin s) ℝ) (X dX : Matrix (Fin n) (Fin p) ℝ) :
    nareFun A B F G P Q (X + dX) - nareFun A B F G P Q X - nareDeriv A B P Q X dX =
      -(dX * P * Qᵀ * dX) := by
  simp only [nareFun, nareDeriv_apply, Matrix.mul_add, Matrix.add_mul]
  abel

private noncomputable def nareQuadBilin {n p s : ℕ} (P : Matrix (Fin p) (Fin s) ℝ)
    (Q : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ →L[ℝ]
      Matrix (Fin n) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ LinearMap.toContinuousLinearMap
        { toFun := fun V ↦ U * P * Qᵀ * V
          map_add' := fun V₁ V₂ ↦ by simp [Matrix.mul_add]
          map_smul' := fun c V ↦ by simp [Matrix.mul_smul] }
      map_add' := fun U₁ U₂ ↦ by
        ext V : 1; simp [Matrix.add_mul]
      map_smul' := fun c U ↦ by
        ext V : 1; simp [Matrix.smul_mul] }

/-- Fréchet differentiability of the NARE residual $\mathcal{R}(X)$ at every
$X \in \mathbb{R}^{n \times p}$ with derivative `nareDeriv A B P Q X`. -/
theorem hasFDerivAt_nareFun {n p r s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (F : Matrix (Fin n) (Fin r) ℝ)
    (G : Matrix (Fin p) (Fin r) ℝ) (P : Matrix (Fin p) (Fin s) ℝ)
    (Q : Matrix (Fin n) (Fin s) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    HasFDerivAt (nareFun A B F G P Q) (nareDeriv A B P Q X) X := by
  let Llin : Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y ↦ A * Y + Y * B
        map_add' := fun Y₁ Y₂ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun c Y ↦ by
          simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add] }
  have hlin : HasFDerivAt (fun Y : Matrix (Fin n) (Fin p) ℝ ↦ F * Gᵀ + (A * Y + Y * B)) Llin X :=
    Llin.hasFDerivAt.const_add (F * Gᵀ)
  have hquad := (nareQuadBilin P Q).hasFDerivAt_of_bilinear (hasFDerivAt_id X) (hasFDerivAt_id X)
  refine (HasFDerivAt.congr_fderiv (hlin.sub hquad)
    (ContinuousLinearMap.ext fun dX ↦ ?_)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun Y ↦ ?_)
  · simp [Llin, nareQuadBilin]
    abel
  · simp only [Pi.sub_apply, nareFun, nareQuadBilin, id_eq,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    abel

end NARE

/-! ### 4. Delay Nonlinear Eigenvalue Problem (`\eqref{eq:NEP}`, `\eqref{eq:neproot}`) -/

section NEP

/-- Nonlinear matrix pencil $T(\lambda) = (M + A) + e^{-2\lambda} B$ from
`\label{sec:nep}` (`\eqref{eq:NEP}`). -/
noncomputable def nepPencil {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (M + A) + Real.exp (-2 * lam) • B

/-- Definitional expansion of `nepPencil`. -/
theorem nepPencil_def {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    nepPencil M A B lam = (M + A) + Real.exp (-2 * lam) • B := rfl

/-- Derivative $T'(\lambda) = -2 e^{-2\lambda} B$ of `nepPencil`. -/
noncomputable def nepPencilDeriv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (-2 * Real.exp (-2 * lam)) • B

/-- Definitional expansion of `nepPencilDeriv`. -/
theorem nepPencilDeriv_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    nepPencilDeriv B lam = (-2 * Real.exp (-2 * lam)) • B := rfl

/-- Scalar derivative of `nepPencil M A B` at $\lambda$. -/
theorem hasDerivAt_nepPencil {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    HasDerivAt (nepPencil M A B) (nepPencilDeriv B lam) lam := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * lam)) lam := by
    simpa [mul_comm] using ((hasDerivAt_id lam).const_mul (-2 : ℝ)).exp
  change HasDerivAt (fun t : ℝ ↦ (M + A) + Real.exp (-2 * t) • B)
    ((-2 * Real.exp (-2 * lam)) • B) lam
  exact (hexp.smul_const B).const_add (M + A)

/-- Fréchet derivative of `nepPencil M A B` at $\lambda$. -/
theorem hasFDerivAt_nepPencil {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    HasFDerivAt (nepPencil M A B)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nepPencilDeriv B lam)) lam :=
  (hasDerivAt_nepPencil M A B lam).hasFDerivAt

/-- Augmented nonlinear eigenvalue root-finding map
$f_{\mathrm{NEP}}(v, \lambda) = (T(\lambda) v - \lambda v,\ 1 - \langle c, v \rangle)$
from `\eqref{eq:neproot}`. -/
noncomputable def nepAugmentedFun {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  ((nepPencil M A B x.2).toEuclideanLin x.1 - x.2 • x.1, 1 - inner ℝ c x.1)

/-- Definitional expansion of `nepAugmentedFun`. -/
theorem nepAugmentedFun_def {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n) × ℝ) :
    nepAugmentedFun M A B c x =
      ((nepPencil M A B x.2).toEuclideanLin x.1 - x.2 • x.1, 1 - inner ℝ c x.1) := rfl

/-- Exact Fréchet derivative $L_{\mathrm{NEP}}((v, \lambda), (\Delta v, \Delta \lambda)) =
((T(\lambda) - \lambda I)\Delta v + \Delta \lambda (T'(\lambda) - I)v,\
-\langle c, \Delta v \rangle)$ from Section C.1. -/
noncomputable def nepAugmentedDeriv {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n) × ℝ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dx ↦
        ((nepPencil M A B x.2 - x.2 • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin dx.1 +
           dx.2 • (nepPencilDeriv B x.2 - 1).toEuclideanLin x.1,
         -inner ℝ c dx.1)
      map_add' := fun dx₁ dx₂ ↦ by
        ext <;> simp [map_add, add_smul, inner_add_right] <;> abel
      map_smul' := fun r dx ↦ by
        ext <;> simp [map_smul, smul_smul, mul_comm r, inner_smul_right] }

/-- Evaluation formula for `nepAugmentedDeriv`. -/
@[simp]
theorem nepAugmentedDeriv_apply {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x dx : EuclideanSpace ℝ (Fin n) × ℝ) :
    nepAugmentedDeriv M A B c x dx =
      ((nepPencil M A B x.2 - x.2 • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin dx.1 +
         dx.2 • (nepPencilDeriv B x.2 - 1).toEuclideanLin x.1,
       -inner ℝ c dx.1) := rfl

private noncomputable def nepMatVecBilin (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) T
      map_add' := fun T₁ T₂ ↦ by simp [map_add]
      map_smul' := fun r T ↦ by simp [map_smul] }

/-- Fréchet differentiability of `nepAugmentedFun M A B c` at every $(v, \lambda)$ with
derivative `nepAugmentedDeriv M A B c (v, \lambda)`. -/
theorem hasFDerivAt_nepAugmentedFun {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n) × ℝ) :
    HasFDerivAt (nepAugmentedFun M A B c) (nepAugmentedDeriv M A B c x) x := by
  have hT : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ nepPencil M A B y.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (nepPencilDeriv B x.2)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) x :=
    (hasFDerivAt_nepPencil M A B x.2).comp x
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
  have hv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ y.1)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
  have hlam : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ y.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
  have hTv := (nepMatVecBilin n).hasFDerivAt_of_bilinear hT hv
  have hlv := (ContinuousLinearMap.lsmul ℝ ℝ).hasFDerivAt_of_bilinear hlam hv
  let normCLM : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ :=
    (innerSL ℝ c).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ 1 - inner ℝ c y.1)
      (-normCLM) x :=
    normCLM.hasFDerivAt.const_sub 1
  have hderiv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ((nepMatVecBilin n) (nepPencil M A B y.2) y.1 -
           (ContinuousLinearMap.lsmul ℝ ℝ) y.2 y.1,
         1 - inner ℝ c y.1))
      (nepAugmentedDeriv M A B c x) x := by
    refine HasFDerivAt.congr_fderiv ((hTv.sub hlv).prodMk hnorm)
      (ContinuousLinearMap.ext fun dx ↦ Prod.ext ?_ rfl)
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.prod_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      map_smul, smul_apply, ContinuousLinearMap.lsmul_apply, neg_apply, nepAugmentedDeriv_apply,
      map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq]
    change (Matrix.toEuclideanLin (nepPencil M A B x.2)) dx.1 +
        dx.2 • (Matrix.toEuclideanLin (nepPencilDeriv B x.2)) x.1 -
        (x.2 • dx.1 + dx.2 • x.1) =
      (Matrix.toEuclideanLin (nepPencil M A B x.2)) dx.1 - x.2 • dx.1 +
        dx.2 • ((Matrix.toEuclideanLin (nepPencilDeriv B x.2)) x.1 - x.1)
    rw [smul_sub]
    abel
  refine hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ Prod.ext ?_ rfl)
  simp [nepAugmentedFun, nepMatVecBilin, Matrix.toEuclideanCLM_apply]

end NEP

/-! ### 5. Nonlinear Eigenvector Problem (`\eqref{eq:nepv}`, `\eqref{eq:nepvroot}`,
`\eqref{eq:nepvrootnormal}`) -/

section NEPv

/-- Orthonormality constraint $g_{\mathrm{orth}}(V) = I_p - V^T V$ from
`\eqref{eq:nepv}` / `\eqref{eq:nepvroot}`. -/
def nepvOrthConstraint {n p : ℕ} (V : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  1 - Vᵀ * V

/-- Definitional expansion of `nepvOrthConstraint`. -/
theorem nepvOrthConstraint_def {n p : ℕ} (V : Matrix (Fin n) (Fin p) ℝ) :
    nepvOrthConstraint V = 1 - Vᵀ * V := rfl

/-- Fréchet derivative $D g_{\mathrm{orth}}(V)[\Delta V] = -(\Delta V^T V + V^T \Delta V)$. -/
noncomputable def nepvOrthConstraintDeriv {n p : ℕ} (V : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dV ↦ -(dVᵀ * V + Vᵀ * dV)
      map_add' := fun dV₁ dV₂ ↦ by
        simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel
      map_smul' := fun c dV ↦ by
        simp only [RingHom.id_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_neg] }

/-- Evaluation formula for `nepvOrthConstraintDeriv`. -/
@[simp]
theorem nepvOrthConstraintDeriv_apply {n p : ℕ} (V dV : Matrix (Fin n) (Fin p) ℝ) :
    nepvOrthConstraintDeriv V dV = -(dVᵀ * V + Vᵀ * dV) := rfl

private noncomputable def gramBilin (n p : ℕ) :
    Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ →L[ℝ]
      Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ LinearMap.toContinuousLinearMap
        { toFun := fun W ↦ Uᵀ * W
          map_add' := fun W₁ W₂ ↦ by simp [Matrix.mul_add]
          map_smul' := fun c W ↦ by simp [Matrix.mul_smul] }
      map_add' := fun U₁ U₂ ↦ by
        ext W : 1; simp [Matrix.transpose_add, Matrix.add_mul]
      map_smul' := fun c U ↦ by
        ext W : 1; simp [Matrix.transpose_smul, Matrix.smul_mul] }

/-- Fréchet differentiability of `nepvOrthConstraint` at every $V \in \mathbb{R}^{n \times p}$
with derivative `nepvOrthConstraintDeriv V`. -/
theorem hasFDerivAt_nepvOrthConstraint {n p : ℕ} (V : Matrix (Fin n) (Fin p) ℝ) :
    HasFDerivAt nepvOrthConstraint (nepvOrthConstraintDeriv V) V := by
  have hgram := (gramBilin n p).hasFDerivAt_of_bilinear (hasFDerivAt_id V) (hasFDerivAt_id V)
  refine (HasFDerivAt.congr_fderiv (hgram.const_sub 1)
    (ContinuousLinearMap.ext fun dV ↦ ?_)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun W ↦ ?_)
  · simp [gramBilin]
    abel
  · simp [nepvOrthConstraint, gramBilin]

/-- Linear normalization constraint $g_{\mathrm{lin}}(V) = I_p - C^T V$ from
`\eqref{eq:nepvrootnormal}`. -/
def nepvLinConstraint {n p : ℕ} (C V : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  1 - Cᵀ * V

/-- Definitional expansion of `nepvLinConstraint`. -/
theorem nepvLinConstraint_def {n p : ℕ} (C V : Matrix (Fin n) (Fin p) ℝ) :
    nepvLinConstraint C V = 1 - Cᵀ * V := rfl

/-- Fréchet derivative $D g_{\mathrm{lin}}(V)[\Delta V] = -C^T \Delta V$. -/
noncomputable def nepvLinConstraintDeriv {n p : ℕ} (C : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dV ↦ -(Cᵀ * dV)
      map_add' := fun dV₁ dV₂ ↦ by simp only [Matrix.mul_add, neg_add]
      map_smul' := fun c dV ↦ by simp only [RingHom.id_apply, Matrix.mul_smul, smul_neg] }

/-- Evaluation formula for `nepvLinConstraintDeriv`. -/
@[simp]
theorem nepvLinConstraintDeriv_apply {n p : ℕ} (C dV : Matrix (Fin n) (Fin p) ℝ) :
    nepvLinConstraintDeriv C dV = -(Cᵀ * dV) := rfl

/-- Fréchet differentiability of `nepvLinConstraint C` at every $V \in \mathbb{R}^{n \times p}$
with derivative `nepvLinConstraintDeriv C`. -/
theorem hasFDerivAt_nepvLinConstraint {n p : ℕ} (C V : Matrix (Fin n) (Fin p) ℝ) :
    HasFDerivAt (nepvLinConstraint C) (nepvLinConstraintDeriv C) V := by
  let L : Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ := -nepvLinConstraintDeriv C
  refine (HasFDerivAt.congr_fderiv (L.hasFDerivAt.const_sub 1)
    (ContinuousLinearMap.ext fun dV ↦ ?_)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun W ↦ ?_)
  · simp [L, neg_neg]
  · simp [L, nepvLinConstraint, sub_eq_add_neg]

/-- Coupled NEPv root-finding map $F(V, \Lambda) = (H(V)V - V\Lambda,\ I_p - V^T V)$ from
`\eqref{eq:nepvroot}`. -/
def nepvOrthRootFun {n p : ℕ}
    (H : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ :=
  (H X.1 * X.1 - X.1 * X.2, nepvOrthConstraint X.1)

/-- Linearly normalized NEPv root-finding map
$\widetilde{F}(V, \Lambda) = (H(V)V - V\Lambda,\ I_p - C^T V)$ from `\eqref{eq:nepvrootnormal}`. -/
def nepvLinRootFun {n p : ℕ}
    (H : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ :=
  (H X.1 * X.1 - X.1 * X.2, nepvLinConstraint C X.1)

/-- Infinitesimal rotational nullspace of the orthogonality constraint (`\cite{Wer2024}`):
when $V^T V = I_p$ and $\Omega \in \mathbb{R}^{p \times p}$ is skew-symmetric
($\Omega^T = -\Omega$), $D g_{\mathrm{orth}}(V)[V \Omega] = 0$. -/
theorem nepvOrthConstraintDeriv_mul_skewSymm {n p : ℕ}
    {V : Matrix (Fin n) (Fin p) ℝ} (hV : Vᵀ * V = 1)
    {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ωᵀ = -Ω) :
    nepvOrthConstraintDeriv V (V * Ω) = 0 := by
  simp only [nepvOrthConstraintDeriv_apply, Matrix.transpose_mul, hΩ, Matrix.neg_mul,
    Matrix.mul_assoc Ω Vᵀ V, ← Matrix.mul_assoc Vᵀ V Ω, hV, Matrix.mul_one, Matrix.one_mul,
    neg_add_cancel, neg_zero]

private lemma transpose_normedSpace_exp {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (NormedSpace.exp A)ᵀ = NormedSpace.exp Aᵀ := by
  let trCLM : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun c M ↦ Matrix.transpose_smul c M }
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • A ^ k)ᵀ) (NormedSpace.exp A)ᵀ := by
    have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A
    rw [NormedSpace.expSeries_apply_eq'] at hs
    exact hs.map trCLM trCLM.continuous
  have h2 : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (Aᵀ) ^ k) (NormedSpace.exp Aᵀ) := by
    have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) Aᵀ
    rw [NormedSpace.expSeries_apply_eq'] at hs
    exact hs
  have heq : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • A ^ k)ᵀ) =
      (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (Aᵀ) ^ k) := by
    funext k
    simp [Matrix.transpose_smul, Matrix.transpose_pow]
  rw [heq] at h1
  exact h1.unique h2

private lemma exp_skewSymm_orthogonal {p : ℕ} {Ω : Matrix (Fin p) (Fin p) ℝ}
    (hΩ : Ωᵀ = -Ω) (t : ℝ) :
    (NormedSpace.exp (t • Ω))ᵀ = NormedSpace.exp (-(t • Ω)) ∧
      (NormedSpace.exp (t • Ω))ᵀ * NormedSpace.exp (t • Ω) = 1 ∧
      NormedSpace.exp (t • Ω) * (NormedSpace.exp (t • Ω))ᵀ = 1 := by
  have htr : (NormedSpace.exp (t • Ω))ᵀ = NormedSpace.exp (-(t • Ω)) := by
    rw [transpose_normedSpace_exp, Matrix.transpose_smul, hΩ, smul_neg]
  have hcomm : Commute (t • Ω) (-(t • Ω)) := (Commute.refl (t • Ω)).neg_right
  let _ : NormedAlgebra ℚ (Matrix (Fin p) (Fin p) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin p) (Fin p) ℝ)
  have hmulR : NormedSpace.exp (t • Ω) * NormedSpace.exp (-(t • Ω)) = 1 := by
    have h := NormedSpace.exp_add_of_commute hcomm
    rw [add_neg_cancel, NormedSpace.exp_zero] at h
    exact h.symm
  have hmulL : NormedSpace.exp (-(t • Ω)) * NormedSpace.exp (t • Ω) = 1 := by
    have h := NormedSpace.exp_add_of_commute hcomm.symm
    rw [neg_add_cancel, NormedSpace.exp_zero] at h
    exact h.symm
  exact ⟨htr, htr ▸ hmulL, htr ▸ hmulR⟩

/-- Continuous family of solutions generated by orthogonal invariance (`\cite{Wer2024}`,
Section C.2): if $F(V, \Lambda) = 0$, $\Omega^T = -\Omega$, and $H(V \exp(t\Omega)) = H(V)$,
then $F(V \exp(t\Omega), \exp(-t\Omega) \Lambda \exp(t\Omega)) = 0$ for every $t \in \mathbb{R}$. -/
theorem nepvOrthRootFun_exp_skewSymm {n p : ℕ}
    {H : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin p) ℝ} {Λ : Matrix (Fin p) (Fin p) ℝ}
    (hroot : nepvOrthRootFun H (V, Λ) = 0)
    {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ωᵀ = -Ω) (t : ℝ)
    (hH : H (V * NormedSpace.exp (t • Ω)) = H V) :
    nepvOrthRootFun H
      (V * NormedSpace.exp (t • Ω),
       NormedSpace.exp (-(t • Ω)) * Λ * NormedSpace.exp (t • Ω)) = 0 := by
  have h1 : H V * V - V * Λ = 0 := congrArg Prod.fst hroot
  have h2 : 1 - Vᵀ * V = 0 := congrArg Prod.snd hroot
  have hV : Vᵀ * V = 1 := (sub_eq_zero.1 h2).symm
  obtain ⟨htr, hQTQ, hQQT⟩ := exp_skewSymm_orthogonal hΩ t
  set Q := NormedSpace.exp (t • Ω)
  refine Prod.ext ?_ ?_
  · calc
      H (V * Q) * (V * Q) - (V * Q) * (NormedSpace.exp (-(t • Ω)) * Λ * Q)
        = H V * (V * Q) - (V * Q) * (Qᵀ * Λ * Q) := by rw [hH, htr]
      _ = (H V * V) * Q - (V * (Q * Qᵀ)) * Λ * Q := by simp only [Matrix.mul_assoc]
      _ = (H V * V - V * Λ) * Q := by rw [hQQT, Matrix.mul_one, Matrix.sub_mul]
      _ = 0 := by rw [h1, Matrix.zero_mul]
  · calc
      nepvOrthConstraint (V * Q)
        = 1 - (V * Q)ᵀ * (V * Q) := rfl
      _ = 1 - Qᵀ * (Vᵀ * V) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 - Qᵀ * Q := by rw [hV, Matrix.mul_one]
      _ = 0 := by rw [hQTQ, sub_self]

/-- Regularity under linear normalization (`\eqref{eq:nepvrootnormal}`): whenever $C^T V = I_p$
(in particular for $C = V^*$ with $(V^*)^T V^* = I_p$), no nonzero skew-symmetric generator
$V \Omega$ lies in $\ker D g_{\mathrm{lin}}(V)$. -/
theorem nepvLinConstraintDeriv_mul_eq_zero_iff {n p : ℕ}
    {C V : Matrix (Fin n) (Fin p) ℝ} (hCV : Cᵀ * V = 1)
    (Ω : Matrix (Fin p) (Fin p) ℝ) :
    nepvLinConstraintDeriv C (V * Ω) = 0 ↔ Ω = 0 := by
  simp only [nepvLinConstraintDeriv_apply, ← Matrix.mul_assoc, hCV, Matrix.one_mul, neg_eq_zero]

end NEPv

end Papers.arxiv_2511_14713
