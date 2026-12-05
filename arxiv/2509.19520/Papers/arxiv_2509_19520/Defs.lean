module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Parabolic Systems with the Cubed Laplacian: Operators and Solution Notions

This module formalizes the core function-space inner products, differential operators, reaction
quasi-nonpositivity condition, and evolutionary solution predicates for the constant-coefficient
convection-diffusion-reaction system with the cubed Laplacian studied by Messoud Efendiev and
Vitali Vougalter (`arXiv:2509.19520v1`):
$$
  \frac{\partial u}{\partial t}
    = A \Delta^3 u + \sum_{i=1}^d \Gamma^i \frac{\partial u}{\partial x_i} - F(u),
  \qquad x \in \mathbb{R}^d,\; t \in [0, \infty),
$$
for $u(x, t) \in \mathbb{R}^N$, diffusion matrix $A \in M_N(\mathbb{R})$, convection matrices
$\Gamma^1, \dots, \Gamma^d \in M_N(\mathbb{R})$, and interaction map
$F : \mathbb{R}^N \to \mathbb{R}^N$.

## Main declarations

* `Papers.«arxiv-2509.19520».inner_lp_scalar_eq_integral`,
  `Papers.«arxiv-2509.19520».inner_lp_euclidean_eq_sum`,
  `Papers.«arxiv-2509.19520».inner_lp_euclidean_eq_sum_integral`,
  `Papers.«arxiv-2509.19520».norm_sq_lp_euclidean_eq_sum`,
  `Papers.«arxiv-2509.19520».inner_lp_euclidean_nonneg`: scalar and componentwise $L^2(\mathbb{R}^d,
  \mathbb{R}^N)$ inner
  product and norm identities on `MeasureTheory.Lp`, together with preservation of nonnegativity for
  almost-everywhere componentwise nonnegative vector fields.
* `Papers.«arxiv-2509.19520».cubedLaplacianRHS`, `Papers.«arxiv-2509.19520».cubedLaplacianRHS_def`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_apply`: spatial
  right-hand side $A \Delta^3 u + \sum_{i=1}^d \Gamma^i \partial_{x_i} u - F(u)$ on
  `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)`.
* `Papers.«arxiv-2509.19520».coordinateDeriv_singleton_proj`,
  `Papers.«arxiv-2509.19520».iteratedLaplacian_proj`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_coord_apply`: coordinate projection formulas
  rewriting the vector system
  in component form.
* `Papers.«arxiv-2509.19520».continuous_cubedLaplacianRHS`,
  `Papers.«arxiv-2509.19520».coordinateDeriv_singleton_comp_smul`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_comp_smul`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_comp_inv_smul`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_comp_inv_smul_apply_smul`: continuity and spatial
  dilation scaling of the
  cubed-Laplacian convection-diffusion-reaction operator.
* `Papers.«arxiv-2509.19520».IsQuasiNonpos`, `Papers.«arxiv-2509.19520».isQuasiNonpos_def`,
  `Papers.«arxiv-2509.19520».isQuasiNonpos_iff`,
  `Papers.«arxiv-2509.19520».IsQuasiNonpos.apply_nonpos`,
  `Papers.«arxiv-2509.19520».IsQuasiNonpos.apply_zero_nonpos`,
  `Papers.«arxiv-2509.19520».isQuasiNonpos_iff_update`: boundary quasi-nonpositivity condition
  $F_k(s_1, \dots, s_{k-1}, 0, s_{k+1}, \dots, s_N) \le 0$ for $s_l \ge 0$ ($l \ne k$).
* `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`,
  `Papers.«arxiv-2509.19520».isL2CubedLaplacianSolution_def`,
  `Papers.«arxiv-2509.19520».isL2CubedLaplacianSolution_iff`,
  `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution.init_eq`,
  `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution.contDiff_space`,
  `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution.exists_lp_deriv`,
  `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution.memLp`,
  `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution.memLp_cubedLaplacianRHS`,
  `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution.memLp_init`,
  `Papers.«arxiv-2509.19520».isL2CubedLaplacianSolution_zero`: evolutionary
  $L^2(\mathbb{R}^d, \mathbb{R}^N)$-differentiable solutions on $[0, \infty)$ with spatial $C^6$
  regularity.
* `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`,
  `Papers.«arxiv-2509.19520».isClassicalCubedLaplacianSolution_def`,
  `Papers.«arxiv-2509.19520».isClassicalCubedLaplacianSolution_iff`,
  `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution.init_eq`,
  `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution.contDiff_space`,
  `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution.hasDerivWithinAt`,
  `Papers.«arxiv-2509.19520».isClassicalCubedLaplacianSolution_zero`: pointwise-in-space classical
  solutions on
  $[0, \infty)$.

## Source correspondence

* `bioc.tex`, Equation `\label{h}` (lines 167–178):
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS`, `Papers.«arxiv-2509.19520».cubedLaplacianRHS_def`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_apply`,
  `Papers.«arxiv-2509.19520».continuous_cubedLaplacianRHS`.
* `bioc.tex`, Equation `\label{h1}` (lines 210–215):
  `Papers.«arxiv-2509.19520».coordinateDeriv_singleton_proj`,
  `Papers.«arxiv-2509.19520».iteratedLaplacian_proj`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_coord_apply`.
* `bioc.tex`, Equations `\label{ip}` and `\label{ipv}`
  (lines 225–240): `Papers.«arxiv-2509.19520».inner_lp_scalar_eq_integral`,
  `Papers.«arxiv-2509.19520».inner_lp_euclidean_eq_sum`,
  `Papers.«arxiv-2509.19520».inner_lp_euclidean_eq_sum_integral`,
  `Papers.«arxiv-2509.19520».norm_sq_lp_euclidean_eq_sum`,
  `Papers.«arxiv-2509.19520».inner_lp_euclidean_nonneg`.
* `bioc.tex`, Equation `\label{fc}` (lines 260–266):
  `Papers.«arxiv-2509.19520».IsQuasiNonpos`, `Papers.«arxiv-2509.19520».isQuasiNonpos_def`,
  `Papers.«arxiv-2509.19520».isQuasiNonpos_iff`,
  `Papers.«arxiv-2509.19520».IsQuasiNonpos.apply_nonpos`,
  `Papers.«arxiv-2509.19520».IsQuasiNonpos.apply_zero_nonpos`,
  `Papers.«arxiv-2509.19520».isQuasiNonpos_iff_update`.
* `bioc.tex`, Section 1–2 evolution setup and `\label{uv}`
  (lines 167–173, 248–260, 323–365): `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`,
  `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`.
* `bioc.tex`, Equation `\label{sc}` spatial scaling (lines 389–401):
  `Papers.«arxiv-2509.19520».coordinateDeriv_singleton_comp_smul`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_comp_smul`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_comp_inv_smul`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_comp_inv_smul_apply_smul`.
-/

public section

namespace Papers.arxiv_2509_19520

open Filter MeasureTheory

/-!
## 1. Scalar and Componentwise $L^2(\mathbb{R}^d, \mathbb{R}^N)$ Inner Products
-/

section L2InnerProduct

/-- On real scalar $L^2(\mathbb{R}^d)$, the Hilbert-space inner product coincides with the Lebesgue
integral of the pointwise product $\int_{\mathbb{R}^d} f(x) g(x)\,dx$. -/
theorem inner_lp_scalar_eq_integral {d : ℕ}
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℝ f g = ∫ x, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- Helper: the product of the $k$-th coordinates of two vector $L^2(\mathbb{R}^d, \mathbb{R}^N)$
fields is Lebesgue integrable on $\mathbb{R}^d$. -/
private theorem integrable_coord_mul {d N : ℕ}
    (u v : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : Fin N) :
    Integrable (fun x ↦ u x k * v x k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hint := L2.integrable_inner (𝕜 := ℝ) (pk.compLp u) (pk.compLp v)
  refine hint.congr ?_
  filter_upwards [pk.coeFn_compLp u, pk.coeFn_compLp v] with x hux hvx
  simp [pk, hux, hvx, mul_comm]

/-- The $L^2(\mathbb{R}^d, \mathbb{R}^N)$ inner product decomposes as the finite sum over
coordinates $k \in \{0, \dots, N - 1\}$ of the componentwise Lebesgue integrals
$\int_{\mathbb{R}^d} u_k(x) v_k(x)\,dx$. -/
theorem inner_lp_euclidean_eq_sum_integral {d N : ℕ}
    (u v : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℝ u v = ∑ k : Fin N, ∫ x, u x k * v x k := by
  rw [L2.inner_def]
  have hpoint : (fun x ↦ inner ℝ (u x) (v x)) = fun x ↦ ∑ k : Fin N, u x k * v x k := by
    funext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [hpoint, integral_finsetSum Finset.univ fun k _ ↦ integrable_coord_mul u v k]

/-- The $L^2(\mathbb{R}^d, \mathbb{R}^N)$ inner product equals the sum over coordinates $k$ of the
scalar $L^2(\mathbb{R}^d)$ inner products of the projected components
`(EuclideanSpace.proj (𝕜 := ℝ) k).compLp u` and `(EuclideanSpace.proj (𝕜 := ℝ) k).compLp v`. -/
theorem inner_lp_euclidean_eq_sum {d N : ℕ}
    (u v : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℝ u v =
      ∑ k : Fin N,
        inner ℝ ((EuclideanSpace.proj (𝕜 := ℝ) k).compLp u)
          ((EuclideanSpace.proj (𝕜 := ℝ) k).compLp v) := by
  rw [inner_lp_euclidean_eq_sum_integral]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  rw [inner_lp_scalar_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [pk.coeFn_compLp u, pk.coeFn_compLp v] with x hux hvx
  simp [pk, hux, hvx]

/-- The squared $L^2(\mathbb{R}^d, \mathbb{R}^N)$ norm equals the sum of the squared scalar
$L^2(\mathbb{R}^d)$ norms of the coordinate projections. -/
theorem norm_sq_lp_euclidean_eq_sum {d N : ℕ}
    (u : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖u‖ ^ 2 = ∑ k : Fin N, ‖(EuclideanSpace.proj (𝕜 := ℝ) k).compLp u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, inner_lp_euclidean_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ real_inner_self_eq_norm_sq _

/-- If two $L^2(\mathbb{R}^d, \mathbb{R}^N)$ vector fields have almost-everywhere nonnegative
components, then their $L^2(\mathbb{R}^d, \mathbb{R}^N)$ inner product is nonnegative. -/
theorem inner_lp_euclidean_nonneg {d N : ℕ}
    {u v : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ k : Fin N, 0 ≤ u x k)
    (hv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ k : Fin N, 0 ≤ v x k) :
    0 ≤ inner ℝ u v := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu, hv] with x hux hvx
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa [RCLike.inner_apply] using mul_nonneg (hvx k) (hux k)

end L2InnerProduct

/-!
## 2. Cubed-Laplacian Convection-Diffusion-Reaction Operator
-/

section CubedLaplacianOperator

/-- Spatial right-hand side
$A \Delta^3 u(x) + \sum_{i=1}^d \Gamma^i \frac{\partial u}{\partial x_i}(x) - F(u(x))$
of the constant-coefficient parabolic system with the cubed Laplacian on
$\mathbb{R}^d \to \mathbb{R}^N$. -/
noncomputable def cubedLaplacianRHS {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  A.toEuclideanLin (InnerProductSpace.iteratedLaplacian 3 u x) +
    ∑ i : Fin d, (Γ i).toEuclideanLin (TauCeti.coordinateDeriv [i] u x) -
    F (u x)

/-- Function-level definitional expansion of `Papers.«arxiv-2509.19520».cubedLaplacianRHS`. -/
theorem cubedLaplacianRHS_def {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) :
    cubedLaplacianRHS A Γ F u = fun x ↦
      A.toEuclideanLin (InnerProductSpace.iteratedLaplacian 3 u x) +
        ∑ i : Fin d, (Γ i).toEuclideanLin (TauCeti.coordinateDeriv [i] u x) -
        F (u x) := by
  rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2509.19520».cubedLaplacianRHS`. -/
@[simp, grind =]
theorem cubedLaplacianRHS_apply {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin d)) :
    cubedLaplacianRHS A Γ F u x =
      A.toEuclideanLin (InnerProductSpace.iteratedLaplacian 3 u x) +
        ∑ i : Fin d, (Γ i).toEuclideanLin (TauCeti.coordinateDeriv [i] u x) -
        F (u x) := by
  rfl

/-- First-order partial differentiation `TauCeti.coordinateDeriv [i]` commutes with projection onto
the $k$-th Euclidean coordinate whenever $u$ is differentiable at $x$. -/
theorem coordinateDeriv_singleton_proj {d N : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) (k : Fin N) :
    (TauCeti.coordinateDeriv [i] u x) k = TauCeti.coordinateDeriv [i] (fun y ↦ u y k) x := by
  let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hcomp : fderiv ℝ (pk ∘ u) x = pk.comp (fderiv ℝ u x) :=
    (pk.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  simpa [TauCeti.coordinateDeriv_cons, pk, Function.comp_def] using
    (DFunLike.congr_fun hcomp (EuclideanSpace.single i 1)).symm

/-- The $m$-fold iterated Laplacian `InnerProductSpace.iteratedLaplacian m` commutes with projection
onto the $k$-th Euclidean coordinate whenever $u$ is $C^{2m}$ at $x$. -/
theorem iteratedLaplacian_proj {d N : ℕ} (m : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ (2 * m : ℕ) u x) (k : Fin N) :
    (InnerProductSpace.iteratedLaplacian m u x) k =
      InnerProductSpace.iteratedLaplacian m (fun y ↦ u y k) x :=
  ((InnerProductSpace.iteratedLaplacian_comp_CLM_nhds
    (EuclideanSpace.proj (𝕜 := ℝ) k) hu).eq_of_nhds).symm

/-- Componentwise expansion of `Papers.«arxiv-2509.19520».cubedLaplacianRHS` at a point $x$ where
$u$ is $C^6$:
$$
  (\mathrm{cubedLaplacianRHS}\, A\, \Gamma\, F\, u\, x)_k
    = \sum_{j=1}^N a_{k,j} \Delta^3 u_j(x)
      + \sum_{i=1}^d \sum_{j=1}^N \gamma^i_{k,j} \frac{\partial u_j}{\partial x_i}(x)
      - F_k(u(x)).
$$ -/
theorem cubedLaplacianRHS_coord_apply {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 6 u x) (k : Fin N) :
    (cubedLaplacianRHS A Γ F u x) k =
      ∑ j : Fin N, A k j * InnerProductSpace.iteratedLaplacian 3 (fun y ↦ u y j) x +
        ∑ i : Fin d, ∑ j : Fin N, Γ i k j * TauCeti.coordinateDeriv [i] (fun y ↦ u y j) x -
        F (u x) k := by
  have hu6 : ContDiffAt ℝ (2 * 3 : ℕ) u x := hu
  have hudiff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  rw [cubedLaplacianRHS_apply]
  simp only [PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedLaplacian_proj 3 hu6 j]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordinateDeriv_singleton_proj hudiff i j]

/-- If $u : \mathbb{R}^d \to \mathbb{R}^N$ is globally $C^6$ and $F : \mathbb{R}^N \to \mathbb{R}^N$
is continuous, then `cubedLaplacianRHS A Γ F u` is continuous on $\mathbb{R}^d$. -/
theorem continuous_cubedLaplacianRHS {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 6 u) (hF : Continuous F) :
    Continuous (cubedLaplacianRHS A Γ F u) := by
  have hlap : Continuous (InnerProductSpace.iteratedLaplacian 3 u) :=
    (hu.iteratedLaplacian (k := 0) (m := 3) (by norm_num)).continuous
  have hterm1 :
      Continuous (fun x ↦ A.toEuclideanLin (InnerProductSpace.iteratedLaplacian 3 u x)) := by
    have h1 : Continuous (fun x ↦
        (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A)
          (InnerProductSpace.iteratedLaplacian 3 u x)) :=
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A).continuous.comp hlap
    simpa only [Matrix.toEuclideanCLM_apply (𝕜 := ℝ)] using h1
  have hterm2_each (i : Fin d) :
      Continuous (fun x ↦ (Γ i).toEuclideanLin (TauCeti.coordinateDeriv [i] u x)) := by
    have hcd : Continuous (TauCeti.coordinateDeriv [i] u) :=
      (hu.coordinateDeriv_of_le [i] (m := 5) (by simp; norm_num)).continuous
    have hi : Continuous (fun x ↦
        (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (Γ i))
          (TauCeti.coordinateDeriv [i] u x)) :=
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (Γ i)).continuous.comp hcd
    simpa only [Matrix.toEuclideanCLM_apply (𝕜 := ℝ)] using hi
  have hterm2 : Continuous
      (fun x ↦ ∑ i : Fin d, (Γ i).toEuclideanLin (TauCeti.coordinateDeriv [i] u x)) := by
    fun_prop
  have hterm3 : Continuous (fun x ↦ F (u x)) := hF.comp hu.continuous
  exact (hterm1.add hterm2).sub hterm3

/-- Under spatial homothety $y \mapsto c \cdot y$, a first-order coordinate derivative scales by $c$
whenever $u$ is differentiable at $c \cdot x$. -/
theorem coordinateDeriv_singleton_comp_smul {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u (c • x)) (i : Fin d) :
    TauCeti.coordinateDeriv [i] (fun y ↦ u (c • y)) x =
      c • TauCeti.coordinateDeriv [i] u (c • x) := by
  let S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hcomp : fderiv ℝ (u ∘ S) x = (fderiv ℝ u (c • x)).comp S := by
    have hSx : DifferentiableAt ℝ u (S x) := by simpa [S] using hu
    simpa [S] using (hSx.hasFDerivAt.comp x S.hasFDerivAt).fderiv
  have heval := DFunLike.congr_fun hcomp (EuclideanSpace.single i 1)
  simpa [TauCeti.coordinateDeriv_cons, S, Function.comp_def, map_smul] using heval

/-- Spatial homothety scaling of `Papers.«arxiv-2509.19520».cubedLaplacianRHS`: replacing $u(y)$ by
$u(c \cdot y)$ scales
the cubed-Laplacian diffusion term by $c^6$, the first-order convection sum by $c$, and evaluates
the reaction term at $u(c \cdot x)$. -/
theorem cubedLaplacianRHS_comp_smul {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u (c • x)) :
    cubedLaplacianRHS A Γ F (fun y ↦ u (c • y)) x =
      c ^ 6 • A.toEuclideanLin (InnerProductSpace.iteratedLaplacian 3 u (c • x)) +
        c • ∑ i : Fin d, (Γ i).toEuclideanLin (TauCeti.coordinateDeriv [i] u (c • x)) -
        F (u (c • x)) := by
  rw [cubedLaplacianRHS_apply]
  have hlap := congrFun (InnerProductSpace.iteratedLaplacian_comp_smul_right 3 c u) x
  rw [hlap, show 2 * 3 = 6 by norm_num, map_smul, Finset.smul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordinateDeriv_singleton_comp_smul c hu i, map_smul]

/-- Inverse-dilation specialization of `Papers.«arxiv-2509.19520».cubedLaplacianRHS_comp_smul` for
$y \mapsto u(\varepsilon^{-1} y)$ with $\varepsilon \ne 0$, scaling the cubed-Laplacian term by
$(\varepsilon^6)^{-1}$ and the convection term by $\varepsilon^{-1}$. -/
theorem cubedLaplacianRHS_comp_inv_smul {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {ε : ℝ} (hε : ε ≠ 0) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u (ε⁻¹ • x)) :
    cubedLaplacianRHS A Γ F (fun z ↦ u (ε⁻¹ • z)) x =
      (ε ^ 6)⁻¹ • A.toEuclideanLin (InnerProductSpace.iteratedLaplacian 3 u (ε⁻¹ • x)) +
        ε⁻¹ • ∑ i : Fin d, (Γ i).toEuclideanLin (TauCeti.coordinateDeriv [i] u (ε⁻¹ • x)) -
        F (u (ε⁻¹ • x)) := by
  have hpow : (ε⁻¹) ^ 6 = (ε ^ 6)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← mul_pow, inv_mul_cancel₀ hε, one_pow])
  rw [cubedLaplacianRHS_comp_smul A Γ F ε⁻¹ hu, hpow]

/-- Rescaled-point form of `Papers.«arxiv-2509.19520».cubedLaplacianRHS_comp_inv_smul` at $x =
\varepsilon \cdot y$ for
$\varepsilon \ne 0$. -/
theorem cubedLaplacianRHS_comp_inv_smul_apply_smul {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {ε : ℝ} (hε : ε ≠ 0) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u y) :
    cubedLaplacianRHS A Γ F (fun z ↦ u (ε⁻¹ • z)) (ε • y) =
      (ε ^ 6)⁻¹ • A.toEuclideanLin (InnerProductSpace.iteratedLaplacian 3 u y) +
        ε⁻¹ • ∑ i : Fin d, (Γ i).toEuclideanLin (TauCeti.coordinateDeriv [i] u y) -
        F (u y) := by
  have hy : ε⁻¹ • (ε • y) = y := inv_smul_smul₀ hε y
  have hu' : DifferentiableAt ℝ u (ε⁻¹ • (ε • y)) := hy.symm ▸ hu
  simpa only [hy] using cubedLaplacianRHS_comp_inv_smul A Γ F hε hu'

end CubedLaplacianOperator

/-!
## 3. Quasi-Nonpositivity Condition on the Reaction Term
-/

section QuasiNonpositivity

/-- A vector field $F : \mathbb{R}^N \to \mathbb{R}^N$ is **quasi-nonpositive** (so that $-F$ is
quasi-monotone / inward-pointing on the boundary of the nonnegative orthant) if for every coordinate
$k$ and every vector $s \in \mathbb{R}^N$ with $s_k = 0$ and $s_l \ge 0$ for all $l \ne k$, one has
$F_k(s) \le 0$. -/
def IsQuasiNonpos {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ (k : Fin N) (s : EuclideanSpace ℝ (Fin N)),
    (∀ l : Fin N, l ≠ k → 0 ≤ s l) → s k = 0 → F s k ≤ 0

/-- Definitional expansion of `Papers.«arxiv-2509.19520».IsQuasiNonpos`. -/
theorem isQuasiNonpos_def {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    IsQuasiNonpos F ↔
      ∀ (k : Fin N) (s : EuclideanSpace ℝ (Fin N)),
        (∀ l : Fin N, l ≠ k → 0 ≤ s l) → s k = 0 → F s k ≤ 0 := by
  rfl

/-- Characterization of `Papers.«arxiv-2509.19520».IsQuasiNonpos` by boundary sign conditions on the
nonnegative
orthant. -/
@[simp, grind =]
theorem isQuasiNonpos_iff {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    IsQuasiNonpos F ↔
      ∀ (k : Fin N) (s : EuclideanSpace ℝ (Fin N)),
        (∀ l : Fin N, l ≠ k → 0 ≤ s l) → s k = 0 → F s k ≤ 0 := by
  rfl

/-- Apply `Papers.«arxiv-2509.19520».IsQuasiNonpos` at a vector $s$ with $s_k = 0$ and nonnegative
off-$k$ coordinates. -/
theorem IsQuasiNonpos.apply_nonpos {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : IsQuasiNonpos F) {k : Fin N} {s : EuclideanSpace ℝ (Fin N)}
    (hs : ∀ l : Fin N, l ≠ k → 0 ≤ s l) (hsk : s k = 0) :
    F s k ≤ 0 := by
  exact hF k s hs hsk

/-- Every quasi-nonpositive map $F$ satisfies $F(0)_k \le 0$ in each coordinate $k$. -/
theorem IsQuasiNonpos.apply_zero_nonpos {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : IsQuasiNonpos F) (k : Fin N) :
    F 0 k ≤ 0 := by
  exact hF k 0 (fun _ _ ↦ le_rfl) rfl

/-- Equivalence between `Papers.«arxiv-2509.19520».IsQuasiNonpos` and the coordinate-update
formulation
$F_k(s_1, \dots, s_{k-1}, 0, s_{k+1}, \dots, s_N) \le 0$ for all $s$ with $s_l \ge 0$
($l \ne k$). -/
theorem isQuasiNonpos_iff_update {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    IsQuasiNonpos F ↔
      ∀ (k : Fin N) (s : EuclideanSpace ℝ (Fin N)),
        (∀ l : Fin N, l ≠ k → 0 ≤ s l) →
        F (WithLp.toLp 2 (Function.update s.ofLp k 0)) k ≤ 0 := by
  refine ⟨fun hF k s hs ↦ ?_, fun h k s hs hsk ↦ ?_⟩
  · refine hF k (WithLp.toLp 2 (Function.update s.ofLp k 0)) (fun l hlk ↦ ?_) ?_
    · simpa [Function.update_of_ne hlk] using hs l hlk
    · simp
  · have hupd : WithLp.toLp 2 (Function.update s.ofLp k 0) = s := by
      ext l
      by_cases hlk : l = k
      · subst hlk
        simpa using hsk.symm
      · simp [Function.update_of_ne hlk]
    simpa only [hupd] using h k s hs

end QuasiNonpositivity

/-!
## 4. Evolutionary Solution Predicates on $[0, \infty)$
-/

section Solutions

/-- An **$L^2(\mathbb{R}^d, \mathbb{R}^N)$ evolutionary solution** on $[0, \infty)$ of the
cubed-Laplacian convection-diffusion-reaction system with initial datum $u_0$:
$u(0) = u_0$, $u(t) \in C^6(\mathbb{R}^d, \mathbb{R}^N)$ for every $t \ge 0$, and there exist
curves $U, W : \mathbb{R} \to L^2(\mathbb{R}^d, \mathbb{R}^N)$ representing $u(t)$ and
`cubedLaplacianRHS A Γ F (u t)` almost everywhere for $t \ge 0$ such that $U$ has right/within-ray
Fréchet derivative $W(t)$ along $[0, \infty)$ at every $t \ge 0$. -/
def IsL2CubedLaplacianSolution {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) : Prop :=
  u 0 = u₀ ∧
  (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 6 (u t)) ∧
  ∃ (U W : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))),
    (∀ t ∈ Set.Ici (0 : ℝ),
      (U t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume] u t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      (W t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume]
        cubedLaplacianRHS A Γ F (u t)) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U (W t) (Set.Ici (0 : ℝ)) t)

/-- Definitional expansion of `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`. -/
theorem isL2CubedLaplacianSolution_def {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) :
    IsL2CubedLaplacianSolution A Γ F u₀ u ↔
      u 0 = u₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 6 (u t)) ∧
      ∃ (U W : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        (∀ t ∈ Set.Ici (0 : ℝ),
          (U t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume] u t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          (W t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume]
            cubedLaplacianRHS A Γ F (u t)) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U (W t) (Set.Ici (0 : ℝ)) t) := by
  rfl

/-- Logical characterization of `Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`. -/
@[simp, grind =]
theorem isL2CubedLaplacianSolution_iff {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)} :
    IsL2CubedLaplacianSolution A Γ F u₀ u ↔
      u 0 = u₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 6 (u t)) ∧
      ∃ (U W : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        (∀ t ∈ Set.Ici (0 : ℝ),
          (U t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume] u t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          (W t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume]
            cubedLaplacianRHS A Γ F (u t)) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U (W t) (Set.Ici (0 : ℝ)) t) := by
  rfl

/-- Extract the initial-value identity $u(0) = u_0$ from
`Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`. -/
theorem IsL2CubedLaplacianSolution.init_eq {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsL2CubedLaplacianSolution A Γ F u₀ u) :
    u 0 = u₀ := by
  exact hu.1

/-- Extract the spatial $C^6$ regularity of $u(t)$ for $t \ge 0$ from
`Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`. -/
theorem IsL2CubedLaplacianSolution.contDiff_space {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsL2CubedLaplacianSolution A Γ F u₀ u) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ContDiff ℝ 6 (u t) := by
  exact hu.2.1 t ht

/-- Extract the $L^2(\mathbb{R}^d, \mathbb{R}^N)$ trajectory and derivative witnesses $(U, W)$ from
`Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`. -/
theorem IsL2CubedLaplacianSolution.exists_lp_deriv {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsL2CubedLaplacianSolution A Γ F u₀ u) :
    ∃ (U W : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      (∀ t ∈ Set.Ici (0 : ℝ),
        (U t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume] u t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        (W t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume]
          cubedLaplacianRHS A Γ F (u t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U (W t) (Set.Ici (0 : ℝ)) t) := by
  exact hu.2.2

/-- Every time slice $u(t)$ ($t \ge 0$) of an $L^2$ cubed-Laplacian solution belongs to
`MemLp · 2 volume`. -/
theorem IsL2CubedLaplacianSolution.memLp {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsL2CubedLaplacianSolution A Γ F u₀ u) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    MemLp (u t) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨U, _, hU, _, _⟩ := hu.exists_lp_deriv
  exact (Lp.memLp (U t)).ae_eq (hU t ht)

/-- For every $t \ge 0$, the spatial operator value `cubedLaplacianRHS A Γ F (u t)` of an $L^2$
cubed-Laplacian solution belongs to `MemLp · 2 volume`. -/
theorem IsL2CubedLaplacianSolution.memLp_cubedLaplacianRHS {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsL2CubedLaplacianSolution A Γ F u₀ u) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    MemLp (cubedLaplacianRHS A Γ F (u t)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨_, W, _, hW, _⟩ := hu.exists_lp_deriv
  exact (Lp.memLp (W t)).ae_eq (hW t ht)

/-- The initial profile $u_0$ of an $L^2$ cubed-Laplacian solution belongs to `MemLp · 2 volume`. -/
theorem IsL2CubedLaplacianSolution.memLp_init {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsL2CubedLaplacianSolution A Γ F u₀ u) :
    MemLp u₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  hu.init_eq ▸ hu.memLp (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))

/-- Equilibrium witness: whenever $F(0) = 0$, the identically zero trajectory is an $L^2$
cubed-Laplacian solution starting from $0$. -/
theorem isL2CubedLaplacianSolution_zero {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : F 0 = 0) :
    IsL2CubedLaplacianSolution A Γ F 0 0 := by
  refine ⟨rfl, fun _ _ ↦ contDiff_const, 0, 0, ?_, ?_, ?_⟩
  · intro _ _
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  · intro _ _
    refine (Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).trans (Eventually.of_forall fun x ↦ ?_)
    simp [cubedLaplacianRHS_apply, hF]
  · intro t _
    exact hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0

/-- A **classical pointwise solution** on $[0, \infty)$ of the cubed-Laplacian
convection-diffusion-reaction system with initial datum $u_0$: $u(0) = u_0$,
$u(t) \in C^6(\mathbb{R}^d, \mathbb{R}^N)$ for every $t \ge 0$, and for every $t \ge 0$ and
$x \in \mathbb{R}^d$, the time trajectory $s \mapsto u(s, x)$ has within-ray derivative
`cubedLaplacianRHS A Γ F (u t) x` along $[0, \infty)$ at $t$. -/
def IsClassicalCubedLaplacianSolution {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) : Prop :=
  u 0 = u₀ ∧
  (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 6 (u t)) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
    HasDerivWithinAt (fun s ↦ u s x) (cubedLaplacianRHS A Γ F (u t) x) (Set.Ici (0 : ℝ)) t)

/-- Definitional expansion of `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`. -/
theorem isClassicalCubedLaplacianSolution_def {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) :
    IsClassicalCubedLaplacianSolution A Γ F u₀ u ↔
      u 0 = u₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 6 (u t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
        HasDerivWithinAt (fun s ↦ u s x)
          (cubedLaplacianRHS A Γ F (u t) x) (Set.Ici (0 : ℝ)) t) := by
  rfl

/-- Logical characterization of `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`. -/
@[simp, grind =]
theorem isClassicalCubedLaplacianSolution_iff {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)} :
    IsClassicalCubedLaplacianSolution A Γ F u₀ u ↔
      u 0 = u₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 6 (u t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
        HasDerivWithinAt (fun s ↦ u s x)
          (cubedLaplacianRHS A Γ F (u t) x) (Set.Ici (0 : ℝ)) t) := by
  rfl

/-- Extract the initial-value identity $u(0) = u_0$ from
`Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`. -/
theorem IsClassicalCubedLaplacianSolution.init_eq {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsClassicalCubedLaplacianSolution A Γ F u₀ u) :
    u 0 = u₀ := by
  exact hu.1

/-- Extract the spatial $C^6$ regularity of $u(t)$ for $t \ge 0$ from
`Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`. -/
theorem IsClassicalCubedLaplacianSolution.contDiff_space {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsClassicalCubedLaplacianSolution A Γ F u₀ u) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ContDiff ℝ 6 (u t) := by
  exact hu.2.1 t ht

/-- Extract the pointwise time-derivative relation along $[0, \infty)$ from
`Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`. -/
theorem IsClassicalCubedLaplacianSolution.hasDerivWithinAt {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsClassicalCubedLaplacianSolution A Γ F u₀ u)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun s ↦ u s x) (cubedLaplacianRHS A Γ F (u t) x) (Set.Ici (0 : ℝ)) t := by
  exact hu.2.2 t ht x

/-- Equilibrium witness: whenever $F(0) = 0$, the identically zero trajectory is a classical
cubed-Laplacian solution starting from $0$. -/
theorem isClassicalCubedLaplacianSolution_zero {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : F 0 = 0) :
    IsClassicalCubedLaplacianSolution A Γ F 0 0 := by
  refine ⟨rfl, fun _ _ ↦ contDiff_const, fun t _ x ↦ ?_⟩
  simpa [cubedLaplacianRHS_apply, hF] using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0

end Solutions

end Papers.arxiv_2509_19520
