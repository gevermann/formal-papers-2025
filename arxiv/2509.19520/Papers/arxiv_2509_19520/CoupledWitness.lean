module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2509_19520.Defs

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Coupled Multi-Dimensional Convection-Reaction System and Non-Vacuity Witnesses

This module constructs a concrete multi-dimensional coupled cooperative convection-reaction system
and proves global nonnegativity-preserving well-posedness in both the classical pointwise sense
(`Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`) and the evolutionary
$L^2(\mathbb{R}^d, \mathbb{R}^2)$
sense (`Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`), witnessing joint satisfiability of
all nonnegativity-
preservation hypotheses for the cubed-Laplacian parabolic system studied by Messoud Efendiev and
Vitali Vougalter (`arXiv:2509.19520v1`):
$$
  \frac{\partial u}{\partial t}
    = A \Delta^3 u + \sum_{i=1}^d \Gamma^i \frac{\partial u}{\partial x_i} - F(u),
  \qquad x \in \mathbb{R}^d,\; t \in [0, \infty).
$$

Specifically, for $N = 2$ and arbitrary spatial dimension $d$:
* `Papers.«arxiv-2509.19520».coupledReactionMatrix` is the non-diagonal cooperative reaction matrix
  $M = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$, satisfying `(-M).IsMetzler` and inducing a
  smooth quasi-nonpositive linear interaction $F(y) = M y \ne 0$.
* `Papers.«arxiv-2509.19520».unitConvectionMatrices d` assigns the nonzero identity convection
  matrix $\Gamma^i = I_2$ to
  each spatial direction $1 \le i \le d$.
* `Papers.«arxiv-2509.19520».coupledConvectionReactionSol d u₀` is the explicit transport-reaction
  trajectory $u(t, x) = \exp(-t M)\, u_0(x + t \mathbf{1})$, which:
  1. preserves componentwise nonnegativity on $[0, \infty)$ for every nonnegative initial profile
     $u_0$ (`Papers.«arxiv-2509.19520».coupledConvectionReactionSol_nonneg`);
  2. satisfies `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution` for every
     $u_0 \in C^6(\mathbb{R}^d, \mathbb{R}^2)$
     (`Papers.«arxiv-2509.19520».isClassicalCubedLaplacianSolution_coupledConvectionReactionSol`);
  3. satisfies `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution` for every
     $u_0 \in C^6(\mathbb{R}^d, \mathbb{R}^2)$ whose coordinate partial derivatives of order at
     most $6$ belong to $L^2(\mathbb{R}^d, \mathbb{R}^2)$
     (`isL2CubedLaplacianSolution_coupledConvectionReactionSol_of_sobolev`), and in particular for
     every $u_0 \in C_c^\infty(\mathbb{R}^d, \mathbb{R}^2)$
     (`Papers.«arxiv-2509.19520».isL2CubedLaplacianSolution_coupledConvectionReactionSol`);
  4. jointly witnesses non-vacuity of all four smooth and Sobolev $L^2$ and classical
     nonnegativity-preservation antecedents in every positive dimension $d \ge 1$
     (`Papers.«arxiv-2509.19520».exists_nontrivial_coupled_nonneg_system`).

## Main declarations

* `Papers.«arxiv-2509.19520».coupledReactionMatrix`,
  `Papers.«arxiv-2509.19520».coupledReactionMatrix_def`,
  `Papers.«arxiv-2509.19520».coupledReactionMatrix_apply`,
  `Papers.«arxiv-2509.19520».isMetzler_neg_coupledReactionMatrix`,
  `Papers.«arxiv-2509.19520».not_isDiag_coupledReactionMatrix`,
  `Papers.«arxiv-2509.19520».isQuasiNonpos_coupledReaction`,
  `Papers.«arxiv-2509.19520».contDiff_coupledReaction`: concrete $2 \times 2$
  coupled cooperative reaction matrix and its Metzler, non-diagonality, quasi-nonpositivity, and
  smoothness properties.
* `Papers.«arxiv-2509.19520».unitConvectionMatrices`,
  `Papers.«arxiv-2509.19520».unitConvectionMatrices_def`,
  `Papers.«arxiv-2509.19520».unitConvectionMatrices_apply`,
  `Papers.«arxiv-2509.19520».isDiag_unitConvectionMatrices`,
  `Papers.«arxiv-2509.19520».unitConvectionMatrices_ne_zero`: unit diagonal convection matrices in
  dimension $d$.
* `Papers.«arxiv-2509.19520».coupledConvectionReactionSol`,
  `Papers.«arxiv-2509.19520».coupledConvectionReactionSol_def`,
  `Papers.«arxiv-2509.19520».coupledConvectionReactionSol_apply`,
  `Papers.«arxiv-2509.19520».coupledConvectionReactionSol_zero`,
  `Papers.«arxiv-2509.19520».coupledConvectionReactionSol_nonneg`,
  `Papers.«arxiv-2509.19520».isClassicalCubedLaplacianSolution_coupledConvectionReactionSol`,
  `Papers.«arxiv-2509.19520».isL2CubedLaplacianSolution_coupledConvectionReactionSol_of_sobolev`,
  `Papers.«arxiv-2509.19520».isL2CubedLaplacianSolution_coupledConvectionReactionSol`,
  `Papers.«arxiv-2509.19520».exists_nontrivial_coupled_nonneg_system`: exact global solution and
  joint non-vacuity
  witness on $\mathbb{R}^d \times [0, \infty)$.

## Source correspondence

* `bioc.tex`, Section 1 (`\label{h}`, `\label{h1}`, `\label{akl}`,
  `\label{fc}`, lines 167–275): `Papers.«arxiv-2509.19520».coupledReactionMatrix`,
  `Papers.«arxiv-2509.19520».unitConvectionMatrices`,
  `Papers.«arxiv-2509.19520».coupledConvectionReactionSol`,
  `Papers.«arxiv-2509.19520».isClassicalCubedLaplacianSolution_coupledConvectionReactionSol`,
  `Papers.«arxiv-2509.19520».isL2CubedLaplacianSolution_coupledConvectionReactionSol_of_sobolev`,
  `Papers.«arxiv-2509.19520».isL2CubedLaplacianSolution_coupledConvectionReactionSol`,
  `Papers.«arxiv-2509.19520».exists_nontrivial_coupled_nonneg_system`.
-/

public section

namespace Papers.arxiv_2509_19520

open Filter MeasureTheory
open scoped ContDiff ENNReal Matrix Topology

/-!
## 1. Coupled Cooperative Reaction and Unit Convection Matrices
-/

section CoupledCoefficients

/-- Concrete $2 \times 2$ coupled cooperative reaction matrix
$\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$, whose negative is Metzler and whose induced
linear map on $\mathbb{R}^2$ is quasi-nonpositive. -/
def coupledReactionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

/-- Definitional expansion of `Papers.«arxiv-2509.19520».coupledReactionMatrix`. -/
theorem coupledReactionMatrix_def :
    coupledReactionMatrix = Matrix.of fun i j ↦ if i = j then (2 : ℝ) else -1 := by
  rfl

/-- Entrywise evaluation formula for `Papers.«arxiv-2509.19520».coupledReactionMatrix`. -/
@[simp, grind =]
theorem coupledReactionMatrix_apply (i j : Fin 2) :
    coupledReactionMatrix i j = if i = j then 2 else -1 := by
  rfl

/-- The negative reaction matrix `-Papers.«arxiv-2509.19520».coupledReactionMatrix` is Metzler (all
off-diagonal entries
equal `1 ≥ 0`). -/
theorem isMetzler_neg_coupledReactionMatrix : (-coupledReactionMatrix).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i j hij
  simp [hij]

/-- `Papers.«arxiv-2509.19520».coupledReactionMatrix` is not diagonal, so the linear reaction $F(u)
= M u$ genuinely
couples the two components. -/
theorem not_isDiag_coupledReactionMatrix : ¬ coupledReactionMatrix.IsDiag := by
  intro h
  have h01 : coupledReactionMatrix 0 1 = 0 := h (by decide)
  simp at h01

/-- The linear reaction map `y ↦ coupledReactionMatrix.toEuclideanLin y` satisfies the boundary
quasi-nonpositivity condition `Papers.«arxiv-2509.19520».IsQuasiNonpos`. -/
theorem isQuasiNonpos_coupledReaction :
    IsQuasiNonpos (fun y ↦ coupledReactionMatrix.toEuclideanLin y) := by
  rw [isQuasiNonpos_def]
  intro k s hs hsk
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases k
  · have hs1 : 0 ≤ s 1 := hs 1 (by decide)
    have hs0 : s 0 = 0 := hsk
    simp [hs0]
    linarith
  · have hs0 : 0 ≤ s 0 := hs 0 (by decide)
    have hs1 : s 1 = 0 := hsk
    simp [hs1]
    linarith

/-- The linear reaction map `y ↦ coupledReactionMatrix.toEuclideanLin y` is $C^1$ (in fact smooth)
on $\mathbb{R}^2$. -/
theorem contDiff_coupledReaction :
    ContDiff ℝ 1 (fun y ↦ coupledReactionMatrix.toEuclideanLin y) :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) coupledReactionMatrix).contDiff

/-- Constant unit convection matrices $\Gamma^i = I_2$ for each coordinate direction
$i \in \{0, \dots, d - 1\}$. -/
def unitConvectionMatrices (d : ℕ) : Fin d → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `Papers.«arxiv-2509.19520».unitConvectionMatrices`. -/
theorem unitConvectionMatrices_def (d : ℕ) :
    unitConvectionMatrices d = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Evaluation formula for `Papers.«arxiv-2509.19520».unitConvectionMatrices`. -/
@[simp, grind =]
theorem unitConvectionMatrices_apply (d : ℕ) (i : Fin d) :
    unitConvectionMatrices d i = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Every convection matrix `Papers.«arxiv-2509.19520».unitConvectionMatrices d i` is diagonal. -/
theorem isDiag_unitConvectionMatrices (d : ℕ) (i : Fin d) :
    (unitConvectionMatrices d i).IsDiag := by
  rw [unitConvectionMatrices_apply]
  exact Matrix.isDiag_one

/-- Every convection matrix `Papers.«arxiv-2509.19520».unitConvectionMatrices d i` is nonzero. -/
theorem unitConvectionMatrices_ne_zero (d : ℕ) (i : Fin d) :
    unitConvectionMatrices d i ≠ 0 := by
  rw [unitConvectionMatrices_apply]
  exact one_ne_zero

end CoupledCoefficients

/-!
## 2. Global Transport-Reaction Solution and Joint Non-Vacuity Witness
-/

section CoupledSolution

/-- Global transport-reaction trajectory $u(t, x) = \exp(-t M)\, u_0(x + t \mathbf{1})$ for
the coupled cooperative convection-reaction system
$\partial_t u = \sum_{i=1}^d \partial_{x_i} u - M u$ with $M = \mathrm{coupledReactionMatrix}$. -/
noncomputable def coupledConvectionReactionSol (d : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 2) :=
  (NormedSpace.exp ((-t) • coupledReactionMatrix)).toEuclideanLin
    (u₀ (x + WithLp.toLp 2 (fun _ : Fin d ↦ t)))

/-- Function-level definitional expansion of
`Papers.«arxiv-2509.19520».coupledConvectionReactionSol`. -/
theorem coupledConvectionReactionSol_def (d : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) :
    coupledConvectionReactionSol d u₀ t = fun x ↦
      (NormedSpace.exp ((-t) • coupledReactionMatrix)).toEuclideanLin
        (u₀ (x + WithLp.toLp 2 (fun _ : Fin d ↦ t))) := by
  rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2509.19520».coupledConvectionReactionSol`. -/
@[simp, grind =]
theorem coupledConvectionReactionSol_apply (d : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coupledConvectionReactionSol d u₀ t x =
      (NormedSpace.exp ((-t) • coupledReactionMatrix)).toEuclideanLin
        (u₀ (x + WithLp.toLp 2 (fun _ : Fin d ↦ t))) := by
  rfl

/-- At $t = 0$, `Papers.«arxiv-2509.19520».coupledConvectionReactionSol` recovers the initial
profile $u_0$. -/
theorem coupledConvectionReactionSol_zero (d : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)) :
    coupledConvectionReactionSol d u₀ 0 = u₀ := by
  funext x
  have h0 : (WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ))) = 0 := by
    ext i
    simp
  rw [coupledConvectionReactionSol_apply, h0, add_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero]
  simp

/-- Because `-Papers.«arxiv-2509.19520».coupledReactionMatrix` is Metzler, the solution semigroup
`NormedSpace.exp ((-t) • coupledReactionMatrix)` preserves componentwise nonnegativity of any
nonnegative initial profile `u₀` for all $t \ge 0$. -/
theorem coupledConvectionReactionSol_nonneg {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hnonneg : ∀ x k, 0 ≤ u₀ x k) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ x k, 0 ≤ coupledConvectionReactionSol d u₀ t x k := by
  intro t ht x k
  have hexp :=
    (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg (-coupledReactionMatrix)).mp
      isMetzler_neg_coupledReactionMatrix t ht
      (u₀ (x + WithLp.toLp 2 (fun _ : Fin d ↦ t))).ofLp
      (fun j ↦ hnonneg _ j) k
  have hsmul : (-t) • coupledReactionMatrix = t • (-coupledReactionMatrix) := by
    rw [neg_smul, smul_neg]
  rw [coupledConvectionReactionSol_apply, Matrix.toLpLin_apply, hsmul]
  exact hexp

private lemma toEuclideanCLM_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_clm : Summable (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (e A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (e A)
  have hhas_mat : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • A ^ k)
      (e.symm (∑' k : ℕ, (k.factorial⁻¹ : ℝ) • (e A) ^ k)) := by
    have h := hsum_clm.hasSum.map e.symm.toAddMonoidHom Matrix.continuous_toEuclideanCLM_symm
    refine h.congr_fun fun k ↦ ?_
    change (k.factorial⁻¹ : ℝ) • A ^ k = e.symm ((k.factorial⁻¹ : ℝ) • (e A) ^ k)
    rw [map_smul, map_pow, e.symm_apply_apply]
  rw [hhas_mat.tsum_eq, e.apply_symm_apply]

private lemma coupledConvectionReactionSol_eq_clm {d : ℕ}
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coupledConvectionReactionSol d u₀ t x =
      NormedSpace.exp (t • (-Matrix.toEuclideanCLM (𝕜 := ℝ) coupledReactionMatrix))
        (u₀ (x + t • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))) := by
  have hvec : WithLp.toLp 2 (fun _ : Fin d ↦ t) =
      t • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by
    ext i
    simp
  have hmat : (-t) • coupledReactionMatrix = t • (-coupledReactionMatrix) := by
    rw [neg_smul, smul_neg]
  rw [coupledConvectionReactionSol_apply, hvec, hmat, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
    toEuclideanCLM_exp, map_smul, map_neg]

private lemma contDiff_coupledConvectionReactionSol_space {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ContDiff ℝ 6 u₀) (t : ℝ) :
    ContDiff ℝ 6 (coupledConvectionReactionSol d u₀ t) := by
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) coupledReactionMatrix
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hfun : coupledConvectionReactionSol d u₀ t =
      fun x ↦ NormedSpace.exp (t • (-T)) (u₀ (x + t • ones)) :=
    funext fun x ↦ coupledConvectionReactionSol_eq_clm u₀ t x
  rw [hfun]
  exact (NormedSpace.exp (t • (-T))).contDiff.comp
    (hu₀.comp (contDiff_id.add contDiff_const))

private lemma cubedLaplacianRHS_coupledConvectionReactionSol_eq {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : Differentiable ℝ u₀) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cubedLaplacianRHS 0 (unitConvectionMatrices d)
      (fun y ↦ coupledReactionMatrix.toEuclideanLin y)
      (coupledConvectionReactionSol d u₀ t) x =
      NormedSpace.exp (t • (-Matrix.toEuclideanCLM (𝕜 := ℝ) coupledReactionMatrix))
        (fderiv ℝ u₀ (x + t • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))
          (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))) +
      ((-Matrix.toEuclideanCLM (𝕜 := ℝ) coupledReactionMatrix) *
        NormedSpace.exp (t • (-Matrix.toEuclideanCLM (𝕜 := ℝ) coupledReactionMatrix)))
        (u₀ (x + t • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))) := by
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) coupledReactionMatrix
  let E : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    NormedSpace.exp (t • (-T))
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hcoord (i : Fin d) :
      TauCeti.coordinateDeriv [i] (coupledConvectionReactionSol d u₀ t) x =
        E (fderiv ℝ u₀ (x + t • ones) (EuclideanSpace.single i 1)) := by
    have hu_eq : coupledConvectionReactionSol d u₀ t = fun y ↦ E (u₀ (y + t • ones)) :=
      funext fun y ↦ coupledConvectionReactionSol_eq_clm u₀ t y
    have hfd_shift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y + t • ones)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).add_const (t • ones)
    have hfd_u : HasFDerivAt (fun y ↦ u₀ (y + t • ones))
        (fderiv ℝ u₀ (x + t • ones)) x :=
      (hu₀ (x + t • ones)).hasFDerivAt.comp x hfd_shift
        |>.congr_fderiv (ContinuousLinearMap.comp_id _)
    have hfd_Eu : HasFDerivAt (fun y ↦ E (u₀ (y + t • ones)))
        (E.comp (fderiv ℝ u₀ (x + t • ones))) x :=
      E.hasFDerivAt.comp x hfd_u
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hu_eq, hfd_Eu.fderiv,
      ContinuousLinearMap.comp_apply]
  have hones : ones = ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [ones]
  have hconv : ∑ i : Fin d, (unitConvectionMatrices d i).toEuclideanLin
      (TauCeti.coordinateDeriv [i] (coupledConvectionReactionSol d u₀ t) x) =
      E (fderiv ℝ u₀ (x + t • ones) ones) := by
    have hsum : ∑ i : Fin d, TauCeti.coordinateDeriv [i] (coupledConvectionReactionSol d u₀ t) x =
        E (fderiv ℝ u₀ (x + t • ones) ones) := by
      simp_rw [hcoord, ← map_sum, ← hones]
    simpa [unitConvectionMatrices_apply] using hsum
  have hreact : ((-T) * E) (u₀ (x + t • ones)) =
      -coupledReactionMatrix.toEuclideanLin (coupledConvectionReactionSol d u₀ t x) := by
    rw [coupledConvectionReactionSol_eq_clm]
    simp [T, E, ones]
  rw [cubedLaplacianRHS_apply, map_zero, LinearMap.zero_apply, zero_add, sub_eq_add_neg]
  simpa [T, E, ones] using congrArg₂ (· + ·) hconv hreact.symm

private lemma hasDerivAt_coupledConvectionReactionSol {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : Differentiable ℝ u₀) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ coupledConvectionReactionSol d u₀ s x)
      (cubedLaplacianRHS 0 (unitConvectionMatrices d)
        (fun y ↦ coupledReactionMatrix.toEuclideanLin y)
        (coupledConvectionReactionSol d u₀ t) x) t := by
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) coupledReactionMatrix
  let E : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ NormedSpace.exp (s • (-T))
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hfun : (fun s ↦ coupledConvectionReactionSol d u₀ s x) =
      fun s ↦ E s (u₀ (x + s • ones)) :=
    funext fun s ↦ coupledConvectionReactionSol_eq_clm u₀ s x
  rw [hfun, cubedLaplacianRHS_coupledConvectionReactionSol_eq hu₀ t x]
  have hE : HasDerivAt E ((-T) * E t) t := hasDerivAt_exp_smul_const' (-T) t
  have harg_shift : HasDerivAt (fun s : ℝ ↦ x + s • ones) ones t := by
    simpa using ((hasDerivAt_id t).smul_const ones).const_add x
  have harg : HasDerivAt (fun s ↦ u₀ (x + s • ones))
      (fderiv ℝ u₀ (x + t • ones) ones) t :=
    (hu₀ (x + t • ones)).hasFDerivAt.comp_hasDerivAt t harg_shift
  rw [add_comm]
  simpa [T, E, ones] using hE.clm_apply harg

/-- For every $C^6$ initial profile $u_0$, `Papers.«arxiv-2509.19520».coupledConvectionReactionSol d
u₀` is a
classical pointwise solution on $[0, \infty)$ to the pure convection-reaction system
$\partial_t u = \sum_{i=1}^d I_2 \partial_{x_i} u - M u$. -/
theorem isClassicalCubedLaplacianSolution_coupledConvectionReactionSol {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ContDiff ℝ 6 u₀) :
    IsClassicalCubedLaplacianSolution 0 (unitConvectionMatrices d)
      (fun y ↦ coupledReactionMatrix.toEuclideanLin y) u₀
      (coupledConvectionReactionSol d u₀) := by
  rw [isClassicalCubedLaplacianSolution_iff]
  refine ⟨coupledConvectionReactionSol_zero d u₀,
    fun t _ ↦ contDiff_coupledConvectionReactionSol_space hu₀ t, fun t _ x ↦ ?_⟩
  exact (hasDerivAt_coupledConvectionReactionSol
    (hu₀.differentiable (by norm_num)) t x).hasDerivWithinAt

/-- Differentiability at `t = 0` in $L^2(\mathbb{R}^d, \mathbb{R}^2)$ of the unit-diagonal
translation curve `r ↦ volume.translateLp 2 (r • ones) (hu₀_lp.toLp u₀)` for a $C^2$ profile
with first- and second-order coordinate derivatives in $L^2$. -/
private lemma hasDerivAt_translateLp_zero {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀_lp : MemLp u₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hD_lp : MemLp (fun x ↦ fderiv ℝ u₀ x (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsob2 : ∀ j i : Fin d,
      MemLp (TauCeti.coordinateDeriv [j, i] u₀) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasDerivAt
      (fun r : ℝ ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).translateLp 2
        (r • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) (hu₀_lp.toLp u₀))
      (hD_lp.toLp (fun x ↦ fderiv ℝ u₀ x (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))))) 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  let D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2) := fun x ↦ fderiv ℝ u₀ x ones
  let U₀ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := hu₀_lp.toLp u₀
  let D₀ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := hD_lp.toLp D
  let τ : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := fun r ↦ μ.translateLp 2 (r • ones) U₀
  have hu₀1 : ContDiff ℝ 1 u₀ := hu₀.of_le (by norm_num)
  have hD_cd1 : ContDiff ℝ 1 D :=
    (hu₀.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hD_eq : D = ∑ i : Fin d, TauCeti.coordinateDeriv [i] u₀ := by
    funext x
    rw [Finset.sum_apply]
    simpa [D, ones, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil] using
      (fderiv ℝ u₀ x).apply_eq_sum_single ones
  have hcdD_lp (j : Fin d) : MemLp (TauCeti.coordinateDeriv [j] D) 2 μ := by
    have hcdD_eq : TauCeti.coordinateDeriv [j] D =
        fun x ↦ ∑ i : Fin d, TauCeti.coordinateDeriv [j, i] u₀ x := by
      have hi_cd (i : Fin d) :
          ContDiff ℝ ([j] : List (Fin d)).length (TauCeti.coordinateDeriv [i] u₀) :=
        hu₀.coordinateDeriv_of_le [i] (by simp; norm_num)
      rw [hD_eq, TauCeti.coordinateDeriv_sum [j] (fun i _ ↦ hi_cd i)]
      funext x
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← TauCeti.coordinateDeriv_append [j] [i] u₀]
      rfl
    rw [hcdD_eq]
    exact memLp_finsetSum Finset.univ (fun i _ ↦ hsob2 j i)
  have hfderivD_lp : MemLp (fderiv ℝ D) 2 μ := by
    have hdom_lp : MemLp (fun x ↦ ∑ j : Fin d, ‖TauCeti.coordinateDeriv [j] D x‖) 2 μ :=
      memLp_finsetSum Finset.univ (fun j _ ↦ (hcdD_lp j).norm)
    refine hdom_lp.mono' (hD_cd1.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    refine (fderiv ℝ D x).opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun w ↦ ?_
    rw [(fderiv ℝ D x).apply_eq_sum_single w]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, mul_comm, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) (norm_nonneg _)
  have hquot_bound (h : ℝ) (hh : h ≠ 0) :
      ‖h⁻¹ • (τ h - τ 0) - D₀‖ₑ ≤ ‖h‖ₑ * (‖ones‖ₑ * eLpNorm (fderiv ℝ D) 2 μ) := by
    let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ h⁻¹ • (u₀ (x + h • ones) - u₀ x) - D x
    have hτ0 : τ 0 = U₀ := by simp [τ]
    have hae : ⇑(h⁻¹ • (τ h - τ 0) - D₀) =ᵐ[μ] q := by
      rw [hτ0]
      filter_upwards [Lp.coeFn_sub (h⁻¹ • (τ h - U₀)) D₀, Lp.coeFn_smul h⁻¹ (τ h - U₀),
        Lp.coeFn_sub (τ h) U₀, hu₀_lp.coeFn_translateLp_toLp (h • ones),
        hu₀_lp.coeFn_toLp, hD_lp.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6]
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        ‖q x‖ₑ ^ (2 : ℝ) ≤
          ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖D (x + (s * h) • ones) - D x‖ₑ ^ (2 : ℝ) := by
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ u₀ (x + r • ones) - r • D x
      have hγ (r : ℝ) : HasDerivAt γ (D (x + r • ones) - D x) r := by
        have h1 : HasDerivAt (fun p : ℝ ↦ x + p • ones) ones r := by
          simpa using ((hasDerivAt_id r).smul_const ones).const_add x
        have h2 : HasDerivAt (fun p : ℝ ↦ u₀ (x + p • ones)) (D (x + r • ones)) r :=
          ((hu₀1.differentiable one_ne_zero) (x + r • ones)).hasFDerivAt.comp_hasDerivAt r h1
        have h3 : HasDerivAt (fun p : ℝ ↦ p • D x) (D x) r := by
          simpa using (hasDerivAt_id r).smul_const (D x)
        exact h2.sub h3
      have hseg := TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply (u := γ) (0 : ℝ) h
        (fun s _ ↦ (hγ (0 + s • h)).differentiableAt)
      have hfd_γ (s : ℝ) :
          ‖fderiv ℝ γ (0 + s • h) h‖ₑ = ‖h‖ₑ * ‖D (x + (s * h) • ones) - D x‖ₑ := by
        rw [(hγ (0 + s • h)).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
          zero_add, smul_eq_mul, eNorm_smul]
      simp_rw [hfd_γ] at hseg
      rw [lintegral_const_mul' _ _ eNorm_ne_top] at hseg
      have hqx_eq : q x = h⁻¹ • (γ (0 + h) - γ 0) := by
        simp only [q, γ, zero_add, zero_smul, add_zero, sub_zero, smul_sub, inv_smul_smul₀ hh]
        abel
      have hqx_le : ‖q x‖ₑ ≤ ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖D (x + (s * h) • ones) - D x‖ₑ := by
        calc ‖q x‖ₑ = ‖h⁻¹‖ₑ * ‖γ (0 + h) - γ 0‖ₑ := by rw [hqx_eq, eNorm_smul]
          _ ≤ ‖h⁻¹‖ₑ * (‖h‖ₑ * ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖D (x + (s * h) • ones) - D x‖ₑ) := by
              gcongr
          _ = ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖D (x + (s * h) • ones) - D x‖ₑ := by
              rw [← mul_assoc, ← eNorm_mul, inv_mul_cancel₀ hh, eNorm_one, one_mul]
      have huniv : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
        rw [Measure.restrict_apply_univ, Real.volume_Icc]
        simp
      calc ‖q x‖ₑ ^ (2 : ℝ)
          ≤ (∫⁻ s in Set.Icc (0 : ℝ) 1, ‖D (x + (s * h) • ones) - D x‖ₑ) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hqx_le (by norm_num)
        _ ≤ ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖D (x + (s * h) • ones) - D x‖ₑ ^ (2 : ℝ) := by
            simpa [huniv] using TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
              (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
              (u := fun s : ℝ ↦ ‖D (x + (s * h) • ones) - D x‖ₑ) (r := 2) (by norm_num)
    have hjoint_meas : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ‖D (p.1 + (p.2 * h) • ones) - D p.1‖ₑ ^ (2 : ℝ)) := by
      have hcont : Continuous
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ D (p.1 + (p.2 * h) • ones) - D p.1) := by
        have hDc : Continuous D := hD_cd1.continuous
        fun_prop
      exact (ENNReal.continuous_rpow_const.comp hcont.eNorm).measurable
    have hlint : ∫⁻ x, ‖q x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ ≤
        ENNReal.ofReal ((|h| * ‖ones‖) ^ (2 : ℝ≥0∞).toReal) *
          ∫⁻ x, ‖fderiv ℝ D x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ := by
      have hto2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [hto2]
      calc ∫⁻ x, ‖q x‖ₑ ^ (2 : ℝ) ∂μ
          ≤ ∫⁻ x, (∫⁻ s in Set.Icc (0 : ℝ) 1, ‖D (x + (s * h) • ones) - D x‖ₑ ^ (2 : ℝ)) ∂μ :=
            lintegral_mono hpt
        _ = ∫⁻ s in Set.Icc (0 : ℝ) 1, (∫⁻ x, ‖D (x + (s * h) • ones) - D x‖ₑ ^ (2 : ℝ) ∂μ) :=
            lintegral_lintegral_swap hjoint_meas.aemeasurable
        _ ≤ ∫⁻ _s in Set.Icc (0 : ℝ) 1,
              (‖h‖ₑ * ‖ones‖ₑ) ^ (2 : ℝ) * ∫⁻ x, ‖fderiv ℝ D x‖ₑ ^ (2 : ℝ) ∂μ := by
            refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
            refine (hD_cd1.lintegral_enorm_comp_add_sub_rpow_le (by norm_num)
              ((s * h) • ones)).trans ?_
            gcongr
            rw [eNorm_smul, eNorm_mul]
            have hs1 : ‖s‖ₑ ≤ 1 := by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hs.1]
              exact ENNReal.ofReal_le_one.mpr hs.2
            calc ‖s‖ₑ * ‖h‖ₑ * ‖ones‖ₑ ≤ 1 * ‖h‖ₑ * ‖ones‖ₑ := by gcongr
              _ = ‖h‖ₑ * ‖ones‖ₑ := by rw [one_mul]
        _ = (‖h‖ₑ * ‖ones‖ₑ) ^ (2 : ℝ) * ∫⁻ x, ‖fderiv ℝ D x‖ₑ ^ (2 : ℝ) ∂μ := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
            simp
        _ = ENNReal.ofReal ((|h| * ‖ones‖) ^ (2 : ℝ)) * ∫⁻ x, ‖fderiv ℝ D x‖ₑ ^ (2 : ℝ) ∂μ := by
            congr 1
            rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm,
              ← ENNReal.ofReal_mul (abs_nonneg h),
              ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg h) (norm_nonneg ones))
                (by norm_num)]
    have hq_cont : Continuous q := by
      have hu0_c : Continuous u₀ := hu₀.continuous
      have hD_c : Continuous D := hD_cd1.continuous
      dsimp only [q]
      fun_prop
    have hel := TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le (c := |h| * ‖ones‖)
      (by positivity) (p := 2) (by norm_num) hq_cont.aestronglyMeasurable hlint
    rw [Lp.eNorm_def, eLpNorm_congr_ae hae]
    refine hel.trans_eq ?_
    rw [ENNReal.ofReal_mul (abs_nonneg h), ← Real.eNorm_eq_ofReal_abs, ofReal_norm, mul_assoc]
  let C_enorm : ℝ≥0∞ := ‖ones‖ₑ * eLpNorm (fderiv ℝ D) 2 μ
  have hC_ne_top : C_enorm ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top eNorm_ne_top hfderivD_lp.eLpNorm_ne_top
  let G : ℝ → ℝ≥0∞ := fun h ↦ if h = 0 then 0 else ‖h⁻¹ • (τ h - τ 0) - D₀‖ₑ
  have hG_tend : Tendsto G (𝓝 0) (𝓝 0) := by
    refine TauCeti.tendsto_nhds_zero_of_le_enorm_mul hC_ne_top (Eventually.of_forall fun h ↦ ?_)
    by_cases hh : h = 0
    · simp [G, hh]
    · simpa [G, hh] using hquot_bound h hh
  have hG_real : Tendsto (fun h : ℝ ↦ (G h).toReal) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ (G h).toReal) (𝓝[≠] 0) (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (hG_tend.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
    simpa only [ENNReal.toReal_zero] using h1
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine hG_real.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hτ0 : τ 0 = U₀ := by simp [τ]
  simp [G, hh, slope_def_module, toReal_eNorm, τ, U₀, D₀, μ, ones, D]

/-- For every $C^6$ initial profile $u_0$ whose coordinate partial derivatives of order at most $6$
belong to $L^2(\mathbb{R}^d, \mathbb{R}^2)$, `Papers.«arxiv-2509.19520».coupledConvectionReactionSol
d u₀` is an
$L^2(\mathbb{R}^d, \mathbb{R}^2)$-differentiable evolutionary solution on $[0, \infty)$ to the
coupled convection-reaction system $\partial_t u = \sum_{i=1}^d I_2 \partial_{x_i} u - M u$. -/
theorem isL2CubedLaplacianSolution_coupledConvectionReactionSol_of_sobolev {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ContDiff ℝ 6 u₀)
    (hsob : ∀ l : List (Fin d), l.length ≤ 6 →
      MemLp (TauCeti.coordinateDeriv l u₀) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsL2CubedLaplacianSolution 0 (unitConvectionMatrices d)
      (fun y ↦ coupledReactionMatrix.toEuclideanLin y) u₀
      (coupledConvectionReactionSol d u₀) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  let T_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) coupledReactionMatrix
  let E_mat : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ NormedSpace.exp (s • (-T_clm))
  let D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2) := fun x ↦ fderiv ℝ u₀ x ones
  have hu₀_lp : MemLp u₀ 2 μ := by simpa [μ] using hsob [] (by simp)
  have hD_eq : D = fun x ↦ ∑ i : Fin d, TauCeti.coordinateDeriv [i] u₀ x := by
    funext x
    simpa [D, ones, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil] using
      (fderiv ℝ u₀ x).apply_eq_sum_single ones
  have hD_lp : MemLp D 2 μ := by
    rw [hD_eq]
    exact memLp_finsetSum Finset.univ (fun i _ ↦ hsob [i] (by simp))
  let U₀ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := hu₀_lp.toLp u₀
  let D₀ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := hD_lp.toLp D
  let τ : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := fun s ↦ μ.translateLp 2 (s • ones) U₀
  have hτ0 : HasDerivAt τ D₀ 0 :=
    hasDerivAt_translateLp_zero (hu₀.of_le (by norm_num)) hu₀_lp hD_lp
      (fun j i ↦ hsob [j, i] (by simp))
  have hτ (t : ℝ) : HasDerivAt τ (μ.translateLp 2 (t • ones) D₀) t := by
    let L_t : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 μ :=
      (μ.translateLp 2 (t • ones)).toLinearIsometry.toContinuousLinearMap
    have hfun : τ = fun s ↦ L_t (τ (s - t)) := by
      funext s
      have hadd : s • ones = t • ones + (s - t) • ones := by
        rw [← add_smul, add_sub_cancel]
      simp only [τ, L_t]
      rw [hadd, Measure.translateLp_add, LinearIsometryEquiv.trans_apply]
      rfl
    have hτ_sub : HasDerivAt (fun s : ℝ ↦ τ (s - t)) D₀ t :=
      (show HasDerivAt τ D₀ (t - t) by simpa only [sub_self] using hτ0).comp_sub_const t t
    rw [hfun]
    exact L_t.hasFDerivAt.comp_hasDerivAt t hτ_sub
  let B := (ContinuousLinearMap.id ℝ
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).compLpL₂ 2 μ
  let U : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := fun s ↦ B (E_mat s) (τ s)
  let W : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := fun s ↦
    B ((-T_clm) * E_mat s) (τ s) + B (E_mat s) (μ.translateLp 2 (s • ones) D₀)
  rw [isL2CubedLaplacianSolution_iff]
  refine ⟨coupledConvectionReactionSol_zero d u₀,
    fun t _ ↦ contDiff_coupledConvectionReactionSol_space hu₀ t, U, W, ?_, ?_, ?_⟩
  · intro t _
    filter_upwards [(E_mat t).coeFn_compLp (τ t), hu₀_lp.coeFn_translateLp_toLp (t • ones)]
      with x h1 h2
    rw [show U t = (E_mat t).compLp (τ t) from rfl, h1, h2, coupledConvectionReactionSol_eq_clm]
  · intro t _
    have hd_u₀ : Differentiable ℝ u₀ := hu₀.differentiable (by norm_num)
    filter_upwards [Lp.coeFn_add (B ((-T_clm) * E_mat t) (τ t))
        (B (E_mat t) (μ.translateLp 2 (t • ones) D₀)),
      ((-T_clm) * E_mat t).coeFn_compLp (τ t),
      hu₀_lp.coeFn_translateLp_toLp (t • ones),
      (E_mat t).coeFn_compLp (μ.translateLp 2 (t • ones) D₀),
      hD_lp.coeFn_translateLp_toLp (t • ones)] with x hadd hE2 htrU hE1 htrD
    rw [show W t = B ((-T_clm) * E_mat t) (τ t) + B (E_mat t) (μ.translateLp 2 (t • ones) D₀)
      from rfl, hadd, Pi.add_apply]
    change (((-T_clm) * E_mat t).compLp (τ t)) x +
        ((E_mat t).compLp (μ.translateLp 2 (t • ones) D₀)) x = _
    rw [hE2, htrU, hE1, htrD, cubedLaplacianRHS_coupledConvectionReactionSol_eq hd_u₀ t x, add_comm]
  · intro t _
    have hBE : HasDerivAt (fun s ↦ B (E_mat s)) (B ((-T_clm) * E_mat t)) t :=
      B.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (-T_clm) t)
    exact ((hBE.clm_apply (hτ t)).congr_deriv rfl).hasDerivWithinAt

/-- Compact support is preserved under iterated coordinate differentiation. -/
private lemma hasCompactSupport_coordinateDeriv_sol {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hcpt : HasCompactSupport u₀) (l : List (Fin d)) :
    HasCompactSupport (TauCeti.coordinateDeriv l u₀) := by
  refine HasCompactSupport.of_support_subset_isCompact hcpt fun x hx ↦ ?_
  by_contra hnot
  have hev : u₀ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  exact hx (by simpa using (hev.coordinateDeriv l).eq_of_nhds)

/-- For every smooth compactly supported initial profile $u_0$,
`Papers.«arxiv-2509.19520».coupledConvectionReactionSol d u₀` is an $L^2(\mathbb{R}^d,
\mathbb{R}^2)$-differentiable
evolutionary solution on $[0, \infty)$ to the coupled convection-reaction system
$\partial_t u = \sum_{i=1}^d I_2 \partial_{x_i} u - M u$. -/
theorem isL2CubedLaplacianSolution_coupledConvectionReactionSol {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ContDiff ℝ ∞ u₀) (hcpt : HasCompactSupport u₀) :
    IsL2CubedLaplacianSolution 0 (unitConvectionMatrices d)
      (fun y ↦ coupledReactionMatrix.toEuclideanLin y) u₀
      (coupledConvectionReactionSol d u₀) :=
  isL2CubedLaplacianSolution_coupledConvectionReactionSol_of_sobolev
    (contDiff_infty.mp hu₀ 6)
    (fun l _ ↦ (hu₀.coordinateDeriv l).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_coordinateDeriv_sol hcpt l))

/-- Joint non-vacuity and satisfiability witness in every positive spatial dimension `d ≠ 0`:
the coupled $2 \times 2$ convection-reaction system with $A = 0$,
$\Gamma^i = \mathrm{unitConvectionMatrices}\, d\, i = I_2$, and
$F(y) = \mathrm{coupledReactionMatrix} \cdot y$ satisfies $F \in C^1$, $A$ is Metzler, every
$\Gamma^i \neq 0$ (and $\exists i, \Gamma^i \neq 0$), $F \neq 0$, and the trajectory
`Papers.«arxiv-2509.19520».coupledConvectionReactionSol d u₀` simultaneously witnesses all four
nonnegativity-
preservation hypotheses:
1. $L^2$ evolutionary solutions from $C_c^\infty(\mathbb{R}^d, \mathbb{R}^2)$ nonnegative data;
2. $L^2$ evolutionary solutions from sixth-order Sobolev $C^6 \cap H^6(\mathbb{R}^d, \mathbb{R}^2)$
   nonnegative data;
3. classical pointwise solutions from $C_c^\infty(\mathbb{R}^d, \mathbb{R}^2)$ nonnegative data;
4. classical pointwise solutions from $C^6 \cap L^2(\mathbb{R}^d, \mathbb{R}^2)$ nonnegative
   data. -/
theorem exists_nontrivial_coupled_nonneg_system (d : ℕ) [NeZero d] :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Γ : Fin d → Matrix (Fin 2) (Fin 2) ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 F ∧
      A.IsMetzler ∧
      (∃ i : Fin d, Γ i ≠ 0) ∧
      (∀ i : Fin d, Γ i ≠ 0) ∧
      F ≠ 0 ∧
      (∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ → (∀ x k, 0 ≤ u₀ x k) →
        ∃ u, IsL2CubedLaplacianSolution A Γ F u₀ u ∧
          ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ x ∂volume, ∀ k : Fin 2, 0 ≤ u t x k) ∧
      (∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ 6 u₀ →
        (∀ l : List (Fin d), l.length ≤ 6 → MemLp (TauCeti.coordinateDeriv l u₀) 2 volume) →
        (∀ x k, 0 ≤ u₀ x k) →
        ∃ u, IsL2CubedLaplacianSolution A Γ F u₀ u ∧
          ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ x ∂volume, ∀ k : Fin 2, 0 ≤ u t x k) ∧
      (∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ → (∀ x k, 0 ≤ u₀ x k) →
        ∃ u, IsClassicalCubedLaplacianSolution A Γ F u₀ u ∧
          ∀ t ∈ Set.Ici (0 : ℝ), ∀ x k, 0 ≤ u t x k) ∧
      (∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ 6 u₀ → MemLp u₀ 2 volume → (∀ x k, 0 ≤ u₀ x k) →
        ∃ u, IsClassicalCubedLaplacianSolution A Γ F u₀ u ∧
          ∀ t ∈ Set.Ici (0 : ℝ), ∀ x k, 0 ≤ u t x k) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ coupledReactionMatrix.toEuclideanLin y
  have hF_ne : F ≠ 0 := by
    intro h
    have h0 : F (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := by
      simp [h]
    dsimp only [F] at h0
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply,
      Fin.sum_univ_two] at h0
    simp at h0
  refine ⟨0, unitConvectionMatrices d, F, contDiff_coupledReaction, Matrix.isMetzler_zero,
    ⟨0, unitConvectionMatrices_ne_zero d 0⟩, unitConvectionMatrices_ne_zero d, hF_ne,
    ?_, ?_, ?_, ?_⟩
  · intro u₀ hu₀ hcpt hnonneg
    exact ⟨coupledConvectionReactionSol d u₀,
      isL2CubedLaplacianSolution_coupledConvectionReactionSol hu₀ hcpt,
      fun t ht ↦ Eventually.of_forall (coupledConvectionReactionSol_nonneg hnonneg t ht)⟩
  · intro u₀ hu₀ hsob hnonneg
    exact ⟨coupledConvectionReactionSol d u₀,
      isL2CubedLaplacianSolution_coupledConvectionReactionSol_of_sobolev hu₀ hsob,
      fun t ht ↦ Eventually.of_forall (coupledConvectionReactionSol_nonneg hnonneg t ht)⟩
  · intro u₀ hu₀ _ hnonneg
    exact ⟨coupledConvectionReactionSol d u₀,
      isClassicalCubedLaplacianSolution_coupledConvectionReactionSol (contDiff_infty.mp hu₀ 6),
      coupledConvectionReactionSol_nonneg hnonneg⟩
  · intro u₀ hu₀ _ hnonneg
    exact ⟨coupledConvectionReactionSol d u₀,
      isClassicalCubedLaplacianSolution_coupledConvectionReactionSol hu₀,
      coupledConvectionReactionSol_nonneg hnonneg⟩

end CoupledSolution

end Papers.arxiv_2509_19520
