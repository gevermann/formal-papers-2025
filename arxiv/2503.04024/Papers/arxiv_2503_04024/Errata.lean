module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, Yue Yu, Joost
   Prins, Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A. Oberai, Thomas J.
   R. Hughes, Mats G. Larson, "An optimal Petrov-Galerkin framework for operator networks",
   arXiv:2503.04024, https://arxiv.org/abs/2503.04024. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2503_04024.BenchmarkPDEs
public import Papers.arxiv_2503_04024.PGVarMiON
public import Papers.arxiv_2503_04024.VariationalPG

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Statement Refinements and Genuine-Carrier Counterexamples

This module formalizes under standard Lean axioms the sharp repaired statements and explicit
counterexamples on canonical Sobolev, quadrature, and trigonometric carriers corresponding to five
statement-level subtleties in `manuscript_arxiv_v1.tex`
(`arXiv:2503.04024v1`):

1. **Riesz Symmetrization and Invertibility of $\mathcal{R}$** (`\eqref{eqn:riesz}`, lines
   140–146, and invertibility remark, lines 200–202):
   * *Sharp repair* (`rieszSymmEquiv`, `rieszSymm_bijective`): when $a$ is coercive on a real
     Hilbert space $V$ and $h_\iota : V \simeq_L H_\dagger$ is a Hilbert-space isomorphism,
     `rieszSymm a hι` and `adjointWeighting ha hι.toContinuousLinearMap` are mutually inverse
     continuous linear isomorphisms $V \simeq_L V$.
   * *Counterexample 1a* (`not_exists_l2_riesz_representer_dirichlet_tent`,
     `not_exists_l2_riesz_operator_dirichlet`): on `unitIntervalOpen` $\Omega = (0, 1) \subset
     \mathbb{R}^1$ with pure diffusion $\kappa = 1$, $\bm{c} = 0$ and the $L^2(0, 1)$ optimal
     norm, the piecewise linear tent function $w_0(x) = \min(x, 1 - x) \in H^1_0(0, 1)$ satisfies
     $a(\varphi, w_0) = 2 \varphi(1/2)$ for all $\varphi \in C_c^\infty(0, 1)$, so no $L^2(0, 1)$
     element (and hence no operator $\mathcal{R} : H^1_0(0, 1) \to H^1_0(0, 1)$) satisfies
     `\eqref{eqn:riesz}`; meanwhile `existsUnique_l2_adjointWeighting_dirichlet` confirms that
     `\eqref{eqn:weakform_for_psi}` remains uniquely solvable in $H^1_0(0, 1)$ for every trial
     function $\varphi \in H^1_0(0, 1)$.
   * *Counterexample 1b* (`not_bijective_rieszSymm_zero`): on $V = H^1_0(0, 1)$ with the $H^1$
     norm ($h_\iota = \mathrm{id}$), the continuous bilinear form $a = 0$ induces
     $\mathcal{R} = 0$, which is not bijective because $w_0 \neq 0$, showing that coercivity
     rather than bilinearity alone is needed for invertibility of $\mathcal{R}$.
2. **Mixed-Boundary Coercivity of Advection–Diffusion** (`\eqref{eqn:pde}`,
   `\eqref{eqn:bilinear_form}`, lines 116–125 and 134–138):
   * *Sharp repairs* (`isCoercive_advectionDiffusionFormMixed_of_nonneg_drift`,
     `isCoercive_advectionDiffusionFormMixed_of_poincare`,
     `isCoercive_advectionDiffusionFormMixed_of_small_drift`): on a connected bounded Lipschitz
     domain $\Omega \subset \mathbb{R}^d$ with $\sigma_\partial(\Gamma_D) > 0$ and
     $0 < \kappa_{\min} \le \kappa$ a.e., `advectionDiffusionFormMixed` is coercive on
     $H^1(\Omega, \Gamma_D)$ whenever the drift diagonal integral is non-negative (as holds when
     $\nabla \cdot \bm{c} = 0$ and $\bm{c} \cdot \bm{n} \ge 0$ on $\Gamma_\eta$) or when
     $\|\bm{c}\|_{L^\infty(\Omega)} \le C_\Omega \kappa_{\min}$ for the mixed-Poincaré constant
     $C_\Omega > 0$.
   * *Counterexample 2* (`not_isCoercive_advectionDiffusionFormMixed_of_inflow`): on
     $\Omega = (0, 1)$ with $\Gamma_D = \{0\}$, $\Gamma_\eta = \{1\} \neq \emptyset$, $\kappa = 1$,
     and smooth divergence-free inflow velocity $c(x) = -4$, the function $u(x) = x \in
     H^1(\Omega, \Gamma_D) \setminus \{0\}$ satisfies $a(u, u) = -1 < 0$, so
     `advectionDiffusionFormMixed` is not coercive without outflow control on $\Gamma_\eta$.
3. **Discrete Quadrature Norm, 1D Boundary-Layer Basis, and 2D Tensor Sine Basis**
   (`\eqref{eqn:disc_L2}`, line 334; `\eqref{eqn:1D_boundarylayerbasis}`, line 945; and
   `\eqref{eqn:2D_puresinebasis}`, line 1098):
   * *Counterexample 3a & repair* (`unsquared_quadrature_sum_neg_on_gaussLegendre`,
     `discreteNormSq_nonneg_of_isPositive`, `discreteNormSq_gaussLegendre_poly_eq_integral`):
     on any $(M + 1)$-point Gauss–Legendre rule on $(0, 1)$, the literal unsquared sum
     $\sum_l \hat{\gamma}_l u(\hat{x}_l)$ evaluates to $-1 < 0$ on $u \equiv -1$, whereas
     `discreteNormSq R.nodes R.weights u` is non-negative and integrates squares of polynomials of
     degree $\le M$ with zero quadrature error.
   * *Counterexample 3b* (`advDiffBoundaryLayerRaw1D`, `advDiffBoundaryLayerRaw1D_same`,
     `advDiffBoundaryLayerRaw1D_zero_ne_zero`): retaining an independent parameter $K \neq \kappa$
     in the second exponential $e^{\frac{c}{K}(1 - x)}$ of `\eqref{eqn:1D_boundarylayerbasis}`
     causes $\Phi_{m+1}(0) \neq 0$ whenever $c, \kappa, K \neq 0$, violating homogeneous Dirichlet
     boundary conditions at $x = 0$, whereas setting $K = \kappa$ recovers `advDiffBoundaryLayer1D`.
   * *Counterexample 3c* (`repeatedXSine2D`, `not_linearIndependent_repeatedX_sine2D`): the
     displayed formula $2 \sin(i \pi x) \sin(j \pi x)$ repeating the first coordinate $x = x_0$ in
     both factors satisfies $\Phi_{1, 2} = \Phi_{2, 1}$ and is therefore linearly dependent.

## Main declarations

* `Papers.arxiv_2503_04024.rieszSymmEquiv`, `Papers.arxiv_2503_04024.rieszSymm_bijective`
* `Papers.arxiv_2503_04024.tentFunction1D`,
  `Papers.arxiv_2503_04024.pureDiffusionDirichlet_ofTestFunction_tentFunction1D`,
  `Papers.arxiv_2503_04024.not_exists_l2_riesz_representer_dirichlet_tent`,
  `Papers.arxiv_2503_04024.not_exists_l2_riesz_operator_dirichlet`,
  `Papers.arxiv_2503_04024.existsUnique_l2_adjointWeighting_dirichlet`,
  `Papers.arxiv_2503_04024.not_bijective_rieszSymm_zero`
* `Papers.arxiv_2503_04024.isCoercive_advectionDiffusionFormMixed_of_nonneg_drift`,
  `Papers.arxiv_2503_04024.isCoercive_advectionDiffusionFormMixed_of_poincare`,
  `Papers.arxiv_2503_04024.isCoercive_advectionDiffusionFormMixed_of_small_drift`,
  `Papers.arxiv_2503_04024.not_isCoercive_advectionDiffusionFormMixed_of_inflow`
* `Papers.arxiv_2503_04024.discreteNormSq_nonneg_of_isPositive`,
  `Papers.arxiv_2503_04024.discreteNormSq_gaussLegendre_poly_eq_integral`,
  `Papers.arxiv_2503_04024.unsquared_quadrature_sum_neg_on_gaussLegendre`,
  `Papers.arxiv_2503_04024.advDiffBoundaryLayerRaw1D`,
  `Papers.arxiv_2503_04024.advDiffBoundaryLayerRaw1D_same`,
  `Papers.arxiv_2503_04024.advDiffBoundaryLayerRaw1D_zero_ne_zero`,
  `Papers.arxiv_2503_04024.repeatedXSine2D`,
  `Papers.arxiv_2503_04024.not_linearIndependent_repeatedX_sine2D`

## Source correspondence

From `manuscript_arxiv_v1.tex` (`arXiv:2503.04024v1`):

* `\eqref{eqn:riesz}` (lines 140–146), `\eqref{eqn:weakform_for_psi}` (lines 204–207), and
  invertibility discussion (lines 200–202): `rieszSymmEquiv`, `rieszSymm_bijective`,
  `not_exists_l2_riesz_representer_dirichlet_tent`, `not_exists_l2_riesz_operator_dirichlet`,
  `existsUnique_l2_adjointWeighting_dirichlet`, `not_bijective_rieszSymm_zero`.
* `\eqref{eqn:pde}` (lines 116–125) and `\eqref{eqn:bilinear_form}` (lines 134–138):
  `isCoercive_advectionDiffusionFormMixed_of_nonneg_drift`,
  `isCoercive_advectionDiffusionFormMixed_of_poincare`,
  `isCoercive_advectionDiffusionFormMixed_of_small_drift`,
  `not_isCoercive_advectionDiffusionFormMixed_of_inflow`,
  `isCoercive_pureDiffusionMixed_unitInterval`.
* `\eqref{eqn:disc_L2}` (line 334): `discreteNormSq_nonneg_of_isPositive`,
  `discreteNormSq_gaussLegendre_poly_eq_integral`, `unsquared_quadrature_sum_neg_on_gaussLegendre`.
* `\eqref{eqn:1D_boundarylayerbasis}` (line 945): `advDiffAuxRaw1D`, `advDiffBoundaryLayerRaw1D`,
  `advDiffBoundaryLayerRaw1D_same`, `advDiffBoundaryLayerRaw1D_zero_ne_zero`.
* `\eqref{eqn:2D_puresinebasis}` (line 1098): `repeatedXSine2D`,
  `repeatedXSine2D_zero_one_eq_one_zero`, `not_linearIndependent_repeatedX_sine2D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04024

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix Polynomial

/-! ### Section 1: Riesz Symmetrization Isomorphism and 1D Dirichlet Counterexamples -/

section RieszSymmetrizationRepair

variable {V H_dag : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag] [CompleteSpace H_dag]

/-- Continuous linear isomorphism `V ≃L[ℝ] V` bundling `rieszSymm a hι` with its continuous inverse
`adjointWeighting ha hι.toContinuousLinearMap` when `a` is coercive on a Hilbert space `V` and
`hι : V ≃L[ℝ] H_dag` is a Hilbert-space isomorphism. -/
def rieszSymmEquiv {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (hι : V ≃L[ℝ] H_dag) :
    V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse (rieszSymm a hι)
    (adjointWeighting ha hι.toContinuousLinearMap)
    (adjointWeighting_rieszSymm ha hι)
    (rieszSymm_adjointWeighting ha hι)

/-- Definitional unfolding of `rieszSymmEquiv`. -/
theorem rieszSymmEquiv_def {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (hι : V ≃L[ℝ] H_dag) :
    rieszSymmEquiv ha hι =
      ContinuousLinearEquiv.equivOfInverse (rieszSymm a hι)
        (adjointWeighting ha hι.toContinuousLinearMap)
        (adjointWeighting_rieszSymm ha hι)
        (rieszSymm_adjointWeighting ha hι) := by rfl

/-- Forward evaluation of `rieszSymmEquiv` agrees with `rieszSymm`. -/
@[simp, grind =]
theorem rieszSymmEquiv_apply {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (hι : V ≃L[ℝ] H_dag)
    (w : V) : rieszSymmEquiv ha hι w = rieszSymm a hι w := by rfl

/-- Inverse evaluation of `rieszSymmEquiv` agrees with `adjointWeighting`. -/
@[simp, grind =]
theorem rieszSymmEquiv_symm_apply {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (hι : V ≃L[ℝ] H_dag) (φ : V) :
    (rieszSymmEquiv ha hι).symm φ = adjointWeighting ha hι.toContinuousLinearMap φ := by rfl

/-- When `a` is coercive on a Hilbert space `V` and `hι : V ≃L[ℝ] H_dag` is a topological linear
isomorphism onto a Hilbert space, the Riesz symmetrization operator `rieszSymm a hι` is
bijective. -/
theorem rieszSymm_bijective {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (hι : V ≃L[ℝ] H_dag) :
    Function.Bijective (rieszSymm a hι) :=
  (rieszSymmEquiv ha hι).bijective

end RieszSymmetrizationRepair

section UnitIntervalCarrier

/-- Linear isometric equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)` sending `t` to `![t]`. -/
private def fin1LinearIsometryEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 ![t]
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp
  map_add' s t := by ext i; fin_cases i; simp
  map_smul' r t := by ext i; fin_cases i; simp
  norm_map' t := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq_eq_abs t

@[simp]
private lemma fin1LinearIsometryEquiv_apply_zero (t : ℝ) :
    fin1LinearIsometryEquiv t 0 = t := rfl

@[simp]
private lemma fin1LinearIsometryEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    fin1LinearIsometryEquiv.symm x = x 0 := rfl

private lemma fin1LinearIsometryEquiv_one_eq_single :
    fin1LinearIsometryEquiv 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp [fin1LinearIsometryEquiv]

/-- Midpoint `1/2` of the unit interval in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalCenter1D : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1 / 2]

/-- Definitional unfolding of `unitIntervalCenter1D`. -/
theorem unitIntervalCenter1D_def :
    unitIntervalCenter1D = WithLp.toLp 2 ![1 / 2] := by rfl

/-- Coordinate evaluation of `unitIntervalCenter1D`. -/
@[simp, grind =]
theorem unitIntervalCenter1D_apply_zero :
    unitIntervalCenter1D 0 = 1 / 2 := by rfl

private lemma dist_fin1_eq_abs (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [← fin1LinearIsometryEquiv.symm.isometry.dist_eq x y, Real.dist_eq]
  rfl

private lemma coe_unitIntervalOpen_eq_image :
    (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) =
      fin1LinearIsometryEquiv '' Set.Ioo (0 : ℝ) 1 := by
  ext x
  rw [mem_unitIntervalOpen_iff]
  constructor
  · intro hx
    exact ⟨x 0, hx, by ext i; fin_cases i; rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht

private lemma setIntegral_unitIntervalOpen_eq_intervalIntegral
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), g x =
      ∫ t in (0 : ℝ)..1, g (fin1LinearIsometryEquiv t) := by
  rw [coe_unitIntervalOpen_eq_image,
    fin1LinearIsometryEquiv.measurePreserving.setIntegral_image_emb
      fin1LinearIsometryEquiv.toHomeomorph.measurableEmbedding,
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma exists_coordLinearW1p1D :
    ∃ v : TauCeti.W1p volume unitIntervalOpen 2,
      TauCeti.W1p.value v =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∧
      TauCeti.W1p.gradient v =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
        fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :=
  TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := unitIntervalOpen) (p := 2)
    (by rw [unitIntervalOpen_def]; exact Metric.isBounded_ball)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

private def coordLinearW1p1D : TauCeti.W1p volume unitIntervalOpen 2 :=
  exists_coordLinearW1p1D.choose

private lemma value_coordLinearW1p1D_ae :
    TauCeti.W1p.value coordLinearW1p1D =ᵐ[
      volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ x 0 := by
  filter_upwards [exists_coordLinearW1p1D.choose_spec.1] with x hx
  change TauCeti.W1p.value exists_coordLinearW1p1D.choose x = x 0
  rw [hx, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  simp

private lemma gradient_coordLinearW1p1D_ae :
    TauCeti.W1p.gradient coordLinearW1p1D =ᵐ[
      volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  filter_upwards [exists_coordLinearW1p1D.choose_spec.2] with x hx
  change TauCeti.W1p.gradient exists_coordLinearW1p1D.choose x =
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  rw [hx, LinearIsometryEquiv.symm_apply_apply]

private def tentW1p1D : TauCeti.W1p volume unitIntervalOpen 2 :=
  coordLinearW1p1D - (2 : ℝ) • TauCeti.W1p.posPartAbove (by simp : (2 : ENNReal) ≠ ∞)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) coordLinearW1p1D

private lemma value_tentW1p1D_ae :
    TauCeti.W1p.value tentW1p1D =ᵐ[
      volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ x 0 - 2 * max (x 0 - 1 / 2) 0 := by
  let pPos := TauCeti.W1p.posPartAbove (by simp : (2 : ENNReal) ≠ ∞)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) coordLinearW1p1D
  have hsub : TauCeti.W1p.value tentW1p1D =
      TauCeti.W1p.value coordLinearW1p1D - (2 : ℝ) • TauCeti.W1p.value pPos := by
    simp only [tentW1p1D, pPos, ← TauCeti.W1p.valueL_apply, map_sub, map_smul]
  rw [hsub]
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value coordLinearW1p1D)
      ((2 : ℝ) • TauCeti.W1p.value pPos),
    Lp.coeFn_smul (2 : ℝ) (TauCeti.W1p.value pPos), value_coordLinearW1p1D_ae,
    TauCeti.W1p.value_posPartAbove_ae (by simp : (2 : ENNReal) ≠ ∞)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) coordLinearW1p1D] with x hx1 hx2 hx3 hx4
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2
  rw [hx1, hx2, hx4, hx3]

private lemma gradient_tentW1p1D_ae :
    TauCeti.W1p.gradient tentW1p1D =ᵐ[
      volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ (if x 0 ≤ 1 / 2 then (1 : ℝ) else -1) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  let pPos := TauCeti.W1p.posPartAbove (by simp : (2 : ENNReal) ≠ ∞)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) coordLinearW1p1D
  have hsub : TauCeti.W1p.gradient tentW1p1D =
      TauCeti.W1p.gradient coordLinearW1p1D - (2 : ℝ) • TauCeti.W1p.gradient pPos := by
    simp only [tentW1p1D, pPos, ← TauCeti.W1p.gradientL_apply, map_sub, map_smul]
  rw [hsub]
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient coordLinearW1p1D)
      ((2 : ℝ) • TauCeti.W1p.gradient pPos),
    Lp.coeFn_smul (2 : ℝ) (TauCeti.W1p.gradient pPos),
    gradient_coordLinearW1p1D_ae, value_coordLinearW1p1D_ae,
    TauCeti.W1p.gradient_posPartAbove_ae (by simp : (2 : ENNReal) ≠ ∞)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) coordLinearW1p1D] with x hx1 hx2 hg hv hgp
  simp only [Pi.sub_apply, Pi.smul_apply] at hx1 hx2
  rw [hx1, hx2, hgp, hg]
  by_cases hle : x 0 ≤ 1 / 2
  · have hnot : x ∉ {y | (1 / 2 : ℝ) < TauCeti.W1p.value coordLinearW1p1D y} := by
      rw [mem_ofPred_eq, hv]; linarith
    rw [Set.indicator_of_notMem hnot, smul_zero, sub_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hle h, one_smul]
  · have hmem : x ∈ {y | (1 / 2 : ℝ) < TauCeti.W1p.value coordLinearW1p1D y} := by
      rw [mem_ofPred_eq, hv]; linarith
    rw [Set.indicator_of_mem hmem, hg, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    ext i; fin_cases i; simp; ring

private lemma tentW1p1D_mem_w1p0Submodule :
    tentW1p1D ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := by
  rw [TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero (by decide : 0 < 1)
    isBoundedLipschitzDomain_unitIntervalOpen]
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 - 2 * max (x 0 - 1 / 2) 0
  have hf_cont : Continuous f :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub
      (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub
        continuous_const).max continuous_const))
  have htr := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn (by decide : 0 < 1)
    isBoundedLipschitzDomain_unitIntervalOpen hf_cont.continuousOn value_tentW1p1D_ae
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  have hmem_fr : ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
      x ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [htr, hmem_fr] with x hx hfr
  rw [hx, Pi.zero_apply]
  have hsp : x ∈ Metric.sphere unitIntervalCenter1D (1 / 2) := by
    rw [unitIntervalOpen_def, Opens.coe_mk, ← unitIntervalCenter1D_def,
      frontier_ball unitIntervalCenter1D (by norm_num)] at hfr
    exact hfr
  rw [Metric.mem_sphere, dist_fin1_eq_abs, unitIntervalCenter1D_apply_zero] at hsp
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2) |>.mp hsp with h1 | h0
  · have hx1 : x 0 = 1 := by linarith
    simp [f, hx1]; norm_num
  · have hx0 : x 0 = 0 := by linarith
    simp [f, hx0]

/-- The piecewise-linear tent function `x ↦ x₀ - 2 max(x₀ - 1/2, 0) = min(x₀, 1 - x₀)` in the
homogeneous Dirichlet Sobolev space `W^{1,2}_0(0, 1)`. -/
def tentFunction1D : TauCeti.W1p0 volume unitIntervalOpen 2 :=
  ⟨tentW1p1D, tentW1p1D_mem_w1p0Submodule⟩

/-- Almost-everywhere value formula for `tentFunction1D` on `(0, 1)`. -/
theorem value_tentFunction1D_ae :
    TauCeti.W1p.value (tentFunction1D : TauCeti.W1p volume unitIntervalOpen 2) =ᵐ[
      volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ min (x 0) (1 - x 0) := by
  filter_upwards [value_tentW1p1D_ae] with x hx
  change TauCeti.W1p.value tentW1p1D x = min (x 0) (1 - x 0)
  rw [hx]
  rcases le_total (x 0) (1 / 2) with hle | hge
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring

/-- Almost-everywhere weak gradient formula for `tentFunction1D` on `(0, 1)`. -/
theorem gradient_tentFunction1D_ae :
    TauCeti.W1p.gradient (tentFunction1D : TauCeti.W1p volume unitIntervalOpen 2) =ᵐ[
      volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ (if x 0 ≤ 1 / 2 then (1 : ℝ) else -1) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  gradient_tentW1p1D_ae

/-- Distributional pairing of `tentFunction1D` against any smooth test function `φ ∈ C_c^∞(0, 1)`:
the pure-diffusion Dirichlet form evaluates to `2 * φ(1/2)` (twice the Dirac mass at `1/2`). -/
theorem pureDiffusionDirichlet_ofTestFunction_tentFunction1D
    (φ : 𝓓(unitIntervalOpen, ℝ)) :
    advectionDiffusionFormDirichlet (pureDiffusionMemLp1D 1)
      ⟨TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      tentFunction1D = 2 * φ unitIntervalCenter1D := by
  rw [advectionDiffusionFormDirichlet_eq_integral]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hgrad_φ : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) =ᵐ[
      volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hint_ae :
      ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        ((1 : ℝ) * ⟪TauCeti.W1p.gradient
            (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) x,
          TauCeti.W1p.gradient (tentFunction1D : TauCeti.W1p volume unitIntervalOpen 2) x⟫_ℝ +
          ⟪(0 : EuclideanSpace ℝ (Fin 1)),
            TauCeti.W1p.gradient
              (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) x⟫_ℝ *
            TauCeti.W1p.value (tentFunction1D : TauCeti.W1p volume unitIntervalOpen 2) x) =
      ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x,
          (if x 0 ≤ 1 / 2 then (1 : ℝ) else -1) • e0⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_φ, gradient_tentFunction1D_ae] with x hx1 hx2
    rw [Subtype.coe_mk, hx1, hx2]; simp [e0]
  rw [hint_ae, setIntegral_unitIntervalOpen_eq_intervalIntegral]
  let g : ℝ → ℝ := fun t ↦ ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (fin1LinearIsometryEquiv t), e0⟫_ℝ
  let f_int : ℝ → ℝ := fun t ↦
    ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (fin1LinearIsometryEquiv t),
      (if (fin1LinearIsometryEquiv t) 0 ≤ 1 / 2 then (1 : ℝ) else -1) • e0⟫_ℝ
  have hψ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (fin1LinearIsometryEquiv s)) (g t) t :=
    fun t ↦ by
      have hφ_fd : HasFDerivAt (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
          (innerSL ℝ (∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (fin1LinearIsometryEquiv t)))
          (fin1LinearIsometryEquiv t) :=
        hasGradientAt_iff_hasFDerivAt.mp ((φ.contDiff.differentiable (by simp) _).hasGradientAt)
      have he_d : HasDerivAt fin1LinearIsometryEquiv e0 t := by
        dsimp only [e0]; rw [← fin1LinearIsometryEquiv_one_eq_single]
        simpa using fin1LinearIsometryEquiv.toContinuousLinearMap.hasDerivAt (x := t)
      exact HasFDerivAt.comp_hasDerivAt t hφ_fd he_d
  have hψ_cont : Continuous g :=
    ((φ.contDiff.continuous_gradient (by simp)).comp
      fin1LinearIsometryEquiv.continuous).inner continuous_const
  have hint_left : IntervalIntegrable f_int volume 0 (1 / 2) := by
    refine (hψ_cont.intervalIntegrable 0 (1 / 2)).congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [f_int, g]
    rw [fin1LinearIsometryEquiv_apply_zero, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h, one_smul]
  have hint_right : IntervalIntegrable f_int volume (1 / 2) 1 := by
    refine (hψ_cont.neg.intervalIntegrable (1 / 2) 1).congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [f_int, g]
    rw [fin1LinearIsometryEquiv_apply_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1), neg_one_smul, inner_neg_right,
      Pi.neg_apply]
  change ∫ t in (0 : ℝ)..1, f_int t = 2 * φ unitIntervalCenter1D
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hleft_eq : ∫ t in (0 : ℝ)..(1 / 2), f_int t =
      φ (fin1LinearIsometryEquiv (1 / 2)) - φ (fin1LinearIsometryEquiv 0) := by
    have hcongr : ∫ t in (0 : ℝ)..(1 / 2), f_int t = ∫ t in (0 : ℝ)..(1 / 2), g t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      dsimp only [f_int, g]
      rw [fin1LinearIsometryEquiv_apply_zero, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h, one_smul]
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ_deriv t)
      (hψ_cont.intervalIntegrable 0 (1 / 2))
  have hright_eq : ∫ t in (1 / 2 : ℝ)..1, f_int t =
      φ (fin1LinearIsometryEquiv (1 / 2)) - φ (fin1LinearIsometryEquiv 1) := by
    have hcongr : ∫ t in (1 / 2 : ℝ)..1, f_int t = ∫ t in (1 / 2 : ℝ)..1, -g t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      dsimp only [f_int, g]
      rw [fin1LinearIsometryEquiv_apply_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1), neg_one_smul, inner_neg_right]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -φ (fin1LinearIsometryEquiv t)) (fun t _ ↦ (hψ_deriv t).neg)
      (hψ_cont.neg.intervalIntegrable (1 / 2) 1)
    linarith
  have hψ0 : φ (fin1LinearIsometryEquiv 0) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h0 := (mem_unitIntervalOpen_iff _).mp (φ.tsupport_subset hmem); simp at h0
  have hψ1 : φ (fin1LinearIsometryEquiv 1) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h1 := (mem_unitIntervalOpen_iff _).mp (φ.tsupport_subset hmem); simp at h1
  have hmid : fin1LinearIsometryEquiv (1 / 2) = unitIntervalCenter1D := by ext i; fin_cases i; rfl
  rw [hleft_eq, hright_eq, hψ0, hψ1, hmid]; ring

private def bump1D (ε : ℝ) (hε0 : 0 < ε) : ContDiffBump unitIntervalCenter1D :=
  ⟨ε / 2, ε, half_pos hε0, half_lt_self hε0⟩

private def bumpTestFunction1D {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2) :
    𝓓(unitIntervalOpen, ℝ) where
  toFun := bump1D ε hε0
  contDiff' := (bump1D ε hε0).contDiff
  hasCompactSupport' := (bump1D ε hε0).hasCompactSupport
  tsupport_subset' := by
    rw [(bump1D ε hε0).tsupport_eq, unitIntervalOpen_def, Opens.coe_mk, ← unitIntervalCenter1D_def]
    exact Metric.closedBall_subset_ball hε2

private lemma bumpTestFunction1D_center {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2) :
    bumpTestFunction1D hε0 hε2 unitIntervalCenter1D = 1 :=
  (bump1D ε hε0).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε0).le)

private def bumpW1p0 {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2) :
    TauCeti.W1p0 volume unitIntervalOpen 2 :=
  ⟨TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 (bumpTestFunction1D hε0 hε2),
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (bumpTestFunction1D hε0 hε2)⟩

private lemma norm_valueL_bumpW1p0_sq_le {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2) :
    ‖TauCeti.W1p0.valueL (bumpW1p0 hε0 hε2)‖ ^ 2 ≤ 2 * ε := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae
    (mu := volume) (Omega := unitIntervalOpen) (p := 2) (bumpTestFunction1D hε0 hε2)
  have hint_congr :
      ∫ x, ⟪TauCeti.W1p0.valueL (bumpW1p0 hε0 hε2) x,
          TauCeti.W1p0.valueL (bumpW1p0 hε0 hε2) x⟫_ℝ
        ∂volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) =
      ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (bumpTestFunction1D hε0 hε2 x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with x hx
    rw [TauCeti.W1p0.valueL_apply, bumpW1p0, Subtype.coe_mk, hx, RCLike.inner_apply,
      conj_trivial, sq]
  rw [hint_congr, setIntegral_unitIntervalOpen_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one]
  have hS_sub : Set.Ioo (1 / 2 - ε) (1 / 2 + ε) ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdom : ∀ t : ℝ, (bumpTestFunction1D hε0 hε2 (fin1LinearIsometryEquiv t)) ^ 2 ≤
      (Set.Ioo (1 / 2 - ε) (1 / 2 + ε)).indicator (fun _ ↦ (1 : ℝ)) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (1 / 2 - ε) (1 / 2 + ε)
    · rw [Set.indicator_of_mem ht]
      have h0 : 0 ≤ bump1D ε hε0 (fin1LinearIsometryEquiv t) := (bump1D ε hε0).nonneg
      have h1 : bump1D ε hε0 (fin1LinearIsometryEquiv t) ≤ 1 := (bump1D ε hε0).le_one
      change (bump1D ε hε0 (fin1LinearIsometryEquiv t)) ^ 2 ≤ 1
      nlinarith
    · rw [Set.indicator_of_notMem ht]
      have hdist : (bump1D ε hε0).rOut ≤
          dist (fin1LinearIsometryEquiv t) unitIntervalCenter1D := by
        rw [dist_fin1_eq_abs, fin1LinearIsometryEquiv_apply_zero,
          unitIntervalCenter1D_apply_zero]
        change ε ≤ |t - 1 / 2|
        rw [le_abs]
        by_contra hlt
        push Not at hlt
        exact ht ⟨by linarith [hlt.2], by linarith [hlt.1]⟩
      have hz : bump1D ε hε0 (fin1LinearIsometryEquiv t) = 0 :=
        (bump1D ε hε0).zero_of_le_dist hdist
      change (bump1D ε hε0 (fin1LinearIsometryEquiv t)) ^ 2 ≤ 0
      simp [hz]
  have hint_φ : IntegrableOn
      (fun t : ℝ ↦ (bumpTestFunction1D hε0 hε2 (fin1LinearIsometryEquiv t)) ^ 2)
      (Set.Ioc 0 1) :=
    (((bumpTestFunction1D hε0 hε2).contDiff.continuous.comp
      fin1LinearIsometryEquiv.continuous).pow 2).integrableOn_Ioc
  have hint_ind : IntegrableOn
      ((Set.Ioo (1 / 2 - ε) (1 / 2 + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ))) (Set.Ioc 0 1) :=
    (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).indicator
      measurableSet_Ioo
  have hle_int := setIntegral_mono hint_φ hint_ind hdom
  have hind_eval : ∫ t in Set.Ioc (0 : ℝ) 1,
      (Set.Ioo (1 / 2 - ε) (1 / 2 + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t = 2 * ε := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hS_sub,
      setIntegral_const, Measure.real_def, Real.volume_Ioo, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  exact hle_int.trans_eq hind_eval

private lemma eps_radius_bounds (M : ℝ) :
    0 < min (1 / 4) (1 / (2 * (M ^ 2 + 1))) ∧
      min (1 / 4) (1 / (2 * (M ^ 2 + 1))) < 1 / 2 ∧
      2 * min (1 / 4) (1 / (2 * (M ^ 2 + 1))) * (M ^ 2 + 1) ≤ 1 := by
  have hden : 0 < 2 * (M ^ 2 + 1) := by positivity
  have hpos : 0 < min (1 / 4) (1 / (2 * (M ^ 2 + 1))) := lt_min (by norm_num) (by positivity)
  have hlt : min (1 / 4) (1 / (2 * (M ^ 2 + 1))) < 1 / 2 :=
    (min_le_left _ _).trans_lt (by norm_num)
  have hbnd : 2 * min (1 / 4) (1 / (2 * (M ^ 2 + 1))) * (M ^ 2 + 1) ≤ 1 := by
    calc 2 * min (1 / 4) (1 / (2 * (M ^ 2 + 1))) * (M ^ 2 + 1)
        ≤ 2 * (1 / (2 * (M ^ 2 + 1))) * (M ^ 2 + 1) := by
          gcongr
          exact min_le_right _ _
      _ = 1 := by field_simp
  exact ⟨hpos, hlt, hbnd⟩

private lemma cs_bump_contradiction {a b ε : ℝ} (hcs : 2 ≤ a * b)
    (ha_sq : a ^ 2 ≤ 2 * ε) (hbnd : 2 * ε * (b ^ 2 + 1) ≤ 1) (hε0 : 0 < ε) : False := by
  have hmul := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hcs
  have h4 : 4 ≤ a ^ 2 * b ^ 2 := by nlinarith
  have h1 : a ^ 2 * b ^ 2 ≤ 1 := by
    calc a ^ 2 * b ^ 2
        ≤ (2 * ε) * b ^ 2 := by gcongr
      _ ≤ 2 * ε * (b ^ 2 + 1) := by nlinarith
      _ ≤ 1 := hbnd
  linarith

/-- `tentFunction1D` is a nonzero element of `W^{1,2}_0(0, 1)`. -/
theorem tentFunction1D_ne_zero : tentFunction1D ≠ 0 := by
  intro h0
  have h00 : (0 : ℝ) < 1 / 4 := by norm_num
  have h02 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hpair := (pureDiffusionDirichlet_ofTestFunction_tentFunction1D
    (bumpTestFunction1D h00 h02)).trans (by rw [bumpTestFunction1D_center h00 h02, mul_one])
  have hz : advectionDiffusionFormDirichlet (pureDiffusionMemLp1D 1)
      (bumpW1p0 h00 h02) tentFunction1D = 0 :=
    (congrArg (advectionDiffusionFormDirichlet (pureDiffusionMemLp1D 1)
      (bumpW1p0 h00 h02)) h0).trans (ContinuousLinearMap.map_zero _)
  exact absurd (hz.symm.trans hpair) (by norm_num)

/-- **Riesz representer non-existence on `(H¹_0(0, 1), L²(0, 1))`**: for the coercive 1D
pure-diffusion Dirichlet form, there is no `v ∈ L²(0, 1)` representing `u ↦ a(u, tentFunction1D)`
with respect to the `L²(0, 1)` inner product. -/
theorem not_exists_l2_riesz_representer_dirichlet_tent :
    ¬ ∃ v : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))),
      ∀ u : TauCeti.W1p0 volume unitIntervalOpen 2,
        advectionDiffusionFormDirichlet (pureDiffusionMemLp1D 1) u tentFunction1D =
          ⟪TauCeti.W1p0.valueL u, v⟫_ℝ := by
  rintro ⟨v, hv⟩
  obtain ⟨hε0, hε2, hbnd⟩ := eps_radius_bounds ‖v‖
  have hpair : ⟪TauCeti.W1p0.valueL (bumpW1p0 hε0 hε2), v⟫_ℝ = 2 := by
    rw [← hv (bumpW1p0 hε0 hε2)]
    exact (pureDiffusionDirichlet_ofTestFunction_tentFunction1D
      (bumpTestFunction1D hε0 hε2)).trans
      (by rw [bumpTestFunction1D_center hε0 hε2, mul_one])
  have hcs : (2 : ℝ) ≤ ‖TauCeti.W1p0.valueL (bumpW1p0 hε0 hε2)‖ * ‖v‖ := by
    calc (2 : ℝ) = |⟪TauCeti.W1p0.valueL (bumpW1p0 hε0 hε2), v⟫_ℝ| := by
          rw [hpair]; norm_num
      _ ≤ ‖TauCeti.W1p0.valueL (bumpW1p0 hε0 hε2)‖ * ‖v‖ := abs_real_inner_le_norm _ _
  exact cs_bump_contradiction hcs (norm_valueL_bumpW1p0_sq_le hε0 hε2) hbnd hε0

/-- **Non-existence of an `L²`-symmetrizing operator `R : H¹_0(0, 1) → H¹_0(0, 1)`**: no mapping
`R` on `W^{1,2}_0(0, 1)` can satisfy `a(u, w) = ⟪u, R w⟫_{L²(0, 1)}` for all
`u, w ∈ W^{1,2}_0(0, 1)` because `(W^{1,2}_0(0, 1), ⟪·, ·⟫_{L²})` is incomplete. -/
theorem not_exists_l2_riesz_operator_dirichlet :
    ¬ ∃ R : TauCeti.W1p0 volume unitIntervalOpen 2 → TauCeti.W1p0 volume unitIntervalOpen 2,
      ∀ u w : TauCeti.W1p0 volume unitIntervalOpen 2,
        advectionDiffusionFormDirichlet (pureDiffusionMemLp1D 1) u w =
          ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL (R w)⟫_ℝ := by
  rintro ⟨R, hR⟩
  exact not_exists_l2_riesz_representer_dirichlet_tent
    ⟨TauCeti.W1p0.valueL (R tentFunction1D), fun u ↦ hR u tentFunction1D⟩

/-- **Well-posedness of the adjoint weighting equation under the `L²(0, 1)` optimal norm**: despite
the non-existence of an `L²` Riesz operator `R`, for every trial function
`φ_trial ∈ W^{1,2}_0(0, 1)` (including `tentFunction1D`) there exists a unique adjoint weighting
function `ψ ∈ W^{1,2}_0(0, 1)` solving `a(w, ψ) = ⟪w, φ_trial⟫_{L²(0, 1)}` for all `w`. -/
theorem existsUnique_l2_adjointWeighting_dirichlet
    (φ_trial : TauCeti.W1p0 volume unitIntervalOpen 2) :
    ∃! ψ : TauCeti.W1p0 volume unitIntervalOpen 2,
      ∀ w : TauCeti.W1p0 volume unitIntervalOpen 2,
        advectionDiffusionFormDirichlet (pureDiffusionMemLp1D 1) w ψ =
          ⟪TauCeti.W1p0.valueL w, TauCeti.W1p0.valueL φ_trial⟫_ℝ :=
  existsUnique_adjointWeighting (isCoercive_pureDiffusion1D zero_lt_one)
    TauCeti.W1p0.valueL φ_trial

/-- **Non-bijectivity of `rieszSymm` without coercivity**: on `V = W^{1,2}_0(0, 1)` equipped with
its complete `H¹` Hilbert norm (`hι = ContinuousLinearEquiv.refl ℝ V`), the zero continuous
bilinear form has `rieszSymm 0 hι = 0`, which is not bijective because `tentFunction1D ≠ 0`. -/
theorem not_bijective_rieszSymm_zero :
    rieszSymm (0 : TauCeti.W1p0 volume unitIntervalOpen 2 →L[ℝ]
        TauCeti.W1p0 volume unitIntervalOpen 2 →L[ℝ] ℝ)
      (ContinuousLinearEquiv.refl ℝ (TauCeti.W1p0 volume unitIntervalOpen 2)) = 0 ∧
    ¬ Function.Bijective
      (rieszSymm (0 : TauCeti.W1p0 volume unitIntervalOpen 2 →L[ℝ]
          TauCeti.W1p0 volume unitIntervalOpen 2 →L[ℝ] ℝ)
        (ContinuousLinearEquiv.refl ℝ (TauCeti.W1p0 volume unitIntervalOpen 2))) := by
  have hzero :
      rieszSymm (0 : TauCeti.W1p0 volume unitIntervalOpen 2 →L[ℝ]
          TauCeti.W1p0 volume unitIntervalOpen 2 →L[ℝ] ℝ)
        (ContinuousLinearEquiv.refl ℝ (TauCeti.W1p0 volume unitIntervalOpen 2)) = 0 :=
    ContinuousLinearMap.ext fun w ↦
      (rieszSymm_eq_iff 0 (ContinuousLinearEquiv.refl ℝ _) w 0).mpr fun u ↦ by simp
  refine ⟨hzero, fun hbij ↦ tentFunction1D_ne_zero ?_⟩
  exact hbij.1 (by simp [hzero])

end UnitIntervalCarrier

/-! ### Section 2: Mixed-Boundary Coercivity Repairs and Inflow Counterexample -/

section MixedBoundaryCoercivity

private lemma memLp_comp_clm_mixed {α F G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : α → F} {p : ENNReal} (L : F →L[ℝ] G) (hf : MemLp f p μ) :
    MemLp (fun x ↦ L (f x)) p μ :=
  MemLp.mono' (hf.norm.const_mul ‖L‖)
    (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ L.le_opNorm (f x))

private def restrictJetBilinMixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : (ℝ × E) →L[ℝ] (ℝ × E)) :
    ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) →L[ℝ] ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.bilinearComp P Q
      map_add' := fun _ _ ↦ by
        apply ContinuousLinearMap.ext; intro _; apply ContinuousLinearMap.ext; intro _; simp
      map_smul' := fun _ _ ↦ by
        apply ContinuousLinearMap.ext; intro _; apply ContinuousLinearMap.ext; intro _; simp }
    (‖P‖ * ‖Q‖)
    fun T ↦ ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun U V ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.bilinearComp_apply]
      calc ‖T (P U) (Q V)‖
          ≤ ‖T‖ * ‖P U‖ * ‖Q V‖ := T.le_opNorm₂ (P U) (Q V)
        _ ≤ ‖T‖ * (‖P‖ * ‖U‖) * (‖Q‖ * ‖V‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (P.le_opNorm U) (norm_nonneg T))
            (Q.le_opNorm V) (norm_nonneg _) (by positivity)
        _ = (‖P‖ * ‖Q‖ * ‖T‖) * ‖U‖ * ‖V‖ := by ring

private lemma memLp_principal_mixed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let P : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  refine (memLp_comp_clm_mixed (restrictJetBilinMixed P P) hcoeff).ae_eq
    (Filter.Eventually.of_forall fun x ↦ ?_)
  apply ContinuousLinearMap.ext; intro U; apply ContinuousLinearMap.ext; intro V
  simp [restrictJetBilinMixed, P]

private lemma memLp_drift_mixed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let P : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  let Q : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
      (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d))
  refine (memLp_comp_clm_mixed (restrictJetBilinMixed P Q) hcoeff).ae_eq
    (Filter.Eventually.of_forall fun x ↦ ?_)
  apply ContinuousLinearMap.ext; intro U; apply ContinuousLinearMap.ext; intro V
  simp [restrictJetBilinMixed, P, Q]

private lemma pointwise_kappa_le_mixed {d : ℕ} {κ_min k : ℝ} (hk : κ_min ≤ k)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    κ_min * ‖v.2‖ ^ 2 ≤
      TauCeti.PDE.energyIntegrand (k • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 v v := by
  rw [TauCeti.PDE.energyIntegrand_self]; simp only [inner_zero_left, zero_mul, add_zero]
  have key : κ_min * ‖v.2‖ ^ 2 ≤ (k • (1 : Matrix (Fin d) (Fin d) ℝ)).toQuadraticForm' v.2 := by
    rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, ← sq]
    exact mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  convert key

private lemma nonneg_drift_algebra {κ_min α_P n_sq g_sq p_int d_int : ℝ}
    (hκ : 0 ≤ κ_min) (hpoinc : α_P * n_sq ≤ g_sq)
    (hprin : κ_min * g_sq ≤ p_int) (hdrift : 0 ≤ d_int) :
    (κ_min * α_P) * n_sq ≤ p_int + d_int := by
  have hp : κ_min * α_P * n_sq ≤ κ_min * g_sq := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpoinc hκ
  linarith

private lemma garding_poincare_algebra {κ_min β' P nv ng q : ℝ}
    (hκ : 0 < κ_min) (hval : 0 ≤ nv)
    (hgard : (κ_min / 2) * ng ^ 2 - (β' ^ 2 / (2 * κ_min)) * nv ^ 2 ≤ q)
    (hpoinc : nv ≤ P * ng) :
    (κ_min ^ 2 - β' ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)) * (nv ^ 2 + ng ^ 2) ≤ q := by
  have hsq : nv ^ 2 ≤ P ^ 2 * ng ^ 2 := by
    have hm := mul_self_le_mul_self hval hpoinc; rw [← sq, ← sq, mul_pow] at hm; exact hm
  have hP1 : 0 < 2 * κ_min * (P ^ 2 + 1) := by positivity
  refine le_trans ?_ hgard
  rw [div_mul_eq_mul_div, div_le_iff₀ hP1]
  have hprod : 0 ≤ (κ_min ^ 2 + β' ^ 2) * (P ^ 2 * ng ^ 2 - nv ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hring : (κ_min / 2 * ng ^ 2 - β' ^ 2 / (2 * κ_min) * nv ^ 2) *
        (2 * κ_min * (P ^ 2 + 1)) -
      (κ_min ^ 2 - β' ^ 2 * P ^ 2) * (nv ^ 2 + ng ^ 2) =
      (κ_min ^ 2 + β' ^ 2) * (P ^ 2 * ng ^ 2 - nv ^ 2) := by field_simp; ring
  linarith

private lemma energyForm_nonneg_drift_lower_bound {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {κ_min α_P : ℝ} (hκ_pos : 0 < κ_min)
    (hκ_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), κ_min ≤ κ x)
    (v : TauCeti.W1p volume Ω 2)
    (hpoinc : α_P * ‖v‖ ^ 2 ≤ ‖TauCeti.W1p.gradient v‖ ^ 2)
    (hdrift_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪c x, TauCeti.W1p.gradient v x⟫_ℝ * TauCeti.W1p.value v x) :
    (κ_min * α_P) * ‖v‖ ^ 2 ≤ advectionDiffusionForm hcoeff v v := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  let J := TauCeti.PDE.jetField v
  have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField (memLp_principal_mixed hcoeff) v v
  have h2 := TauCeti.PDE.integrable_energyIntegrand_jetField (memLp_drift_mixed hcoeff) v v
  rw [advectionDiffusionForm_def, TauCeti.PDE.energyFormH1L_apply, TauCeti.PDE.energyFormH1_def]
  have hsplit : ∫ x in Ωs, TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0
        (J x) (J x) =
      (∫ x in Ωs, TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) 0 0 (J x) (J x)) +
      (∫ x in Ωs, TauCeti.PDE.energyIntegrand 0 (c x) 0 (J x) (J x)) := by
    rw [← integral_add h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [J, TauCeti.PDE.energyIntegrand_apply])
  have hprin_lb : κ_min * ‖TauCeti.W1p.gradient v‖ ^ 2 ≤
      ∫ x in Ωs, TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) 0 0 (J x) (J x) := by
    have hgrad_int := TauCeti.PDE.integrable_norm_jetField_snd_sq v
    have hint := integral_mono_ae (hgrad_int.const_mul κ_min) h1
      (hκ_lower.mono fun x hx ↦ by
        change κ_min * ‖(J x).2‖ ^ 2 ≤
          TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) 0 0 (J x) (J x)
        rw [advectionDiffusionMatrix_apply]
        exact pointwise_kappa_le_mixed hx (J x))
    have hc1 := integral_const_mul κ_min (fun x ↦ ‖(J x).2‖ ^ 2) (μ := volume.restrict Ωs)
    have hnorm := TauCeti.PDE.integral_norm_jetField_snd_sq_eq_norm_gradient_sq v
    exact (hc1.trans (congrArg _ hnorm)).symm.trans_le hint
  have hdrift_eq : ∫ x in Ωs, TauCeti.PDE.energyIntegrand 0 (c x) 0 (J x) (J x) =
      ∫ x in Ωs, ⟪c x, TauCeti.W1p.gradient v x⟫_ℝ * TauCeti.W1p.value v x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [J, TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
        TauCeti.PDE.driftForm_apply])
  dsimp only [Ωs, J] at hsplit hprin_lb hdrift_eq
  rw [hsplit, hdrift_eq]
  exact nonneg_drift_algebra hκ_pos.le hpoinc hprin_lb hdrift_nn

/-- **Mixed-boundary coercivity under non-negative drift energy**: on a preconnected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if the Dirichlet boundary part `ΓD` has positive surface
measure (`0 < σ_∂(ΓD)`), `0 < κ_min ≤ κ` a.e., and the drift integral `∫_Ω ⟪c, ∇u⟫ u` is
non-negative for all `u ∈ H¹(Ω, ΓD)` (as holds when `∇ · c = 0` and `c · n ≥ 0` on `Γ_η`), then
`advectionDiffusionFormMixed` is coercive on `H¹(Ω, ΓD)`. -/
theorem isCoercive_advectionDiffusionFormMixed_of_nonneg_drift {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {κ_min : ℝ} (hκ_pos : 0 < κ_min)
    (hκ_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), κ_min ≤ κ x)
    (hdrift_nonneg : ∀ u : TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD,
      0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪c x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) :
    IsCoercive (advectionDiffusionFormMixed hd hΩ ΓD hcoeff) := by
  obtain ⟨α_P, hα_pos, hpoinc⟩ := TauCeti.PDE.exists_poincare_scalarMixedDirichlet hd hΩ hconn hΓD
  refine ⟨κ_min * α_P, mul_pos hκ_pos hα_pos, fun u ↦ ?_⟩
  rw [advectionDiffusionFormMixed_apply, ← Submodule.norm_coe u, mul_assoc, ← sq]
  exact energyForm_nonneg_drift_lower_bound hcoeff hκ_pos hκ_lower
    (u : TauCeti.W1p volume Ω 2) (hpoinc (u : TauCeti.W1p volume Ω 2) u.2) (hdrift_nonneg u)

private lemma energyForm_poincare_lower_bound {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {κ_min β P : ℝ} (hκ_pos : 0 < κ_min)
    (hκ_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), κ_min ≤ κ x)
    (hc_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ β)
    (v : TauCeti.W1p volume Ω 2)
    (hpoinc : ‖TauCeti.W1p.value v‖ ≤ P * ‖TauCeti.W1p.gradient v‖) :
    (κ_min ^ 2 - (max β 0) ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)) * ‖v‖ ^ 2 ≤
      advectionDiffusionForm hcoeff v v := by
  have hgrad_int := TauCeti.PDE.integrable_norm_jetField_snd_sq v
  have hval_int := TauCeti.PDE.integrable_jetField_fst_sq v
  have hgard := TauCeti.PDE.garding_energyFormIntegral_self_of_bounds
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (a := advectionDiffusionMatrix κ) (b := c) (c := 0)
    (U := TauCeti.PDE.jetField v) hκ_pos
    (hκ_lower.mono fun x hx ξ ↦ by
      rw [advectionDiffusionMatrix_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, ← sq]
      exact mul_le_mul_of_nonneg_right hx (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (hc_bound.mono fun x hx ↦ hx.trans (le_max_left β 0))
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    ((hgrad_int.const_mul (κ_min / 2)).sub (hval_int.const_mul ((max β 0) ^ 2 / (2 * κ_min))))
    (TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff _ _)
  have hgard' :
      (κ_min / 2) * ‖TauCeti.W1p.gradient v‖ ^ 2 -
        ((max β 0) ^ 2 / (2 * κ_min)) * ‖TauCeti.W1p.value v‖ ^ 2 ≤
      advectionDiffusionForm hcoeff v v := by
    have hsub := integral_sub (hgrad_int.const_mul (κ_min / 2))
      (hval_int.const_mul ((max β 0) ^ 2 / (2 * κ_min)))
    have hc1 := integral_const_mul (κ_min / 2) (fun x ↦ ‖(TauCeti.PDE.jetField v x).2‖ ^ 2)
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    have hc2 := integral_const_mul ((max β 0) ^ 2 / (2 * κ_min))
      (fun x ↦ (TauCeti.PDE.jetField v x).1 ^ 2)
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    have h1 := TauCeti.PDE.integral_norm_jetField_snd_sq_eq_norm_gradient_sq v
    have h2 := TauCeti.PDE.integral_jetField_fst_sq_eq_norm_value_sq v
    have hEq := hsub.trans (congrArg₂ (· - ·) (hc1.trans (congrArg _ h1))
      (hc2.trans (congrArg _ h2)))
    have hgard1 : TauCeti.PDE.energyFormIntegral
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
          (advectionDiffusionMatrix κ) c 0
          (TauCeti.PDE.jetField v) (TauCeti.PDE.jetField v) =
        advectionDiffusionForm hcoeff v v := by
      rw [advectionDiffusionForm_def, TauCeti.PDE.energyFormH1L_apply]
      exact (TauCeti.PDE.energyFormIntegral_def _ _ _ _ _ _).trans
        (TauCeti.PDE.energyFormH1_def _ _ _ _ _).symm
    exact hEq.symm.trans_le (hgard.trans_eq hgard1)
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v]
  exact garding_poincare_algebra hκ_pos (norm_nonneg _) hgard' hpoinc

/-- **Mixed-boundary coercivity under an explicit mixed-Poincaré constant**: if `0 ≤ P` bounds
`‖u‖_{L²(Ω)} ≤ P * ‖∇u‖_{L²(Ω)}` on `H¹(Ω, ΓD)` and the drift bound satisfies `β * P < κ_min`,
then `advectionDiffusionFormMixed` is coercive on `H¹(Ω, ΓD)`. -/
theorem isCoercive_advectionDiffusionFormMixed_of_poincare {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {κ_min β P : ℝ} (hκ_pos : 0 < κ_min) (hP_nonneg : 0 ≤ P)
    (hκ_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), κ_min ≤ κ x)
    (hc_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ β)
    (hpoinc : ∀ u : TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD,
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
        P * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖)
    (hsmall : β * P < κ_min) :
    IsCoercive (advectionDiffusionFormMixed hd hΩ ΓD hcoeff) := by
  have hsmall' : max β 0 * P < κ_min := by
    have hlt := TauCeti.PDE.max_mul_max_lt_of_mul_lt hκ_pos hsmall
    rwa [max_eq_left hP_nonneg] at hlt
  have hCpos : 0 < (κ_min ^ 2 - (max β 0) ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)) :=
    TauCeti.PDE.energyFormH1_poincare_constant_pos (le_max_right β 0) hP_nonneg hsmall'
  refine ⟨(κ_min ^ 2 - (max β 0) ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)), hCpos, fun u ↦ ?_⟩
  rw [advectionDiffusionFormMixed_apply, ← Submodule.norm_coe u, mul_assoc, ← sq]
  exact energyForm_poincare_lower_bound hcoeff hκ_pos hκ_lower hc_bound
    (u : TauCeti.W1p volume Ω 2) (hpoinc u)

/-- **Mixed-boundary coercivity under small drift**: on any preconnected bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`) with `0 < σ_∂(ΓD)`, there exists a domain constant `C_Ω > 0` such that
`advectionDiffusionFormMixed` is coercive whenever `0 < κ_min ≤ κ` a.e. and
`‖c‖_{L^∞(Ω)} ≤ C_Ω * κ_min`. -/
theorem isCoercive_advectionDiffusionFormMixed_of_small_drift {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ∃ C_Ω : ℝ, 0 < C_Ω ∧
      ∀ {κ : EuclideanSpace ℝ (Fin d) → ℝ}
        {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        (hcoeff : MemLp
          (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        {κ_min β : ℝ},
        0 < κ_min →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), κ_min ≤ κ x) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ β) →
        β ≤ C_Ω * κ_min →
        IsCoercive (advectionDiffusionFormMixed hd hΩ ΓD hcoeff) := by
  obtain ⟨α_P, hα_pos, hpoinc⟩ := TauCeti.PDE.exists_poincare_scalarMixedDirichlet hd hΩ hconn hΓD
  have hsqrt_pos : 0 < Real.sqrt α_P := Real.sqrt_pos.mpr hα_pos
  refine ⟨Real.sqrt α_P / 2, by positivity,
    fun {κ c} hcoeff {κ_min β} hκ_pos hκ_lower hc_bound hβ ↦ ?_⟩
  refine isCoercive_advectionDiffusionFormMixed_of_poincare hd hΩ ΓD hcoeff hκ_pos
    (P := 1 / Real.sqrt α_P) (by positivity) hκ_lower hc_bound (fun u ↦ ?_) ?_
  · have h1 := hpoinc (u : TauCeti.W1p volume Ω 2) u.2
    have hval_le : ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
        ‖(u : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖]
    have hsq : (Real.sqrt α_P * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖) ^ 2 ≤
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα_pos.le]
      exact (mul_le_mul_of_nonneg_left hval_le hα_pos.le).trans h1
    have hlin : Real.sqrt α_P * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ :=
      le_of_sq_le_sq hsq (norm_nonneg _)
    rw [one_div_mul_eq_div, le_div_iff₀ hsqrt_pos, mul_comm]
    exact hlin
  · have hlt : β * (1 / Real.sqrt α_P) ≤ κ_min / 2 := by
      rw [mul_one_div, div_le_iff₀ hsqrt_pos]
      linarith
    linarith

/-- Singleton Dirichlet boundary `Γ_D = {0}` of `unitIntervalOpen`. -/
def leftEndpointSet1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {leftEndpoint1D}

/-- The singleton Dirichlet boundary `Γ_D = {0}` has positive 0-dimensional boundary measure
`σ_∂({0}) = 1 > 0` on `unitIntervalOpen`, while the complementary Neumann boundary contains `1`. -/
theorem surfaceMeasure_leftEndpointSet1D_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) leftEndpointSet1D ∧
      rightEndpoint1D ∈
        frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) \ leftEndpointSet1D := by
  have h0_fr : leftEndpoint1D ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [leftEndpoint1D_def, unitIntervalOpen_def, Opens.coe_mk, ← unitIntervalCenter1D_def,
      frontier_ball unitIntervalCenter1D (by norm_num), Metric.mem_sphere, dist_fin1_eq_abs]
    change |(0 : ℝ) - 1 / 2| = 1 / 2
    norm_num
  have h1_fr : rightEndpoint1D ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [rightEndpoint1D_def, unitIntervalOpen_def, Opens.coe_mk, ← unitIntervalCenter1D_def,
      frontier_ball unitIntervalCenter1D (by norm_num), Metric.mem_sphere, dist_fin1_eq_abs]
    change |(1 : ℝ) - 1 / 2| = 1 / 2
    norm_num
  refine ⟨?_, h1_fr, fun hmem ↦ ?_⟩
  · rw [leftEndpointSet1D, TauCeti.PDE.euclideanSurfaceMeasure_apply _ (measurableSet_singleton _),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h0_fr)]
    change (0 : ℝ≥0∞) < μHE[0] {leftEndpoint1D}
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_zero,
      MeasureTheory.Measure.hausdorffMeasure_zero_singleton]
    exact zero_lt_one
  · have heq : rightEndpoint1D 0 = leftEndpoint1D 0 := congrArg (fun x ↦ x 0) hmem
    rw [rightEndpoint1D_def, leftEndpoint1D_def] at heq
    change (1 : ℝ) = 0 at heq
    norm_num at heq

/-- Positive instantiation of `isCoercive_advectionDiffusionFormMixed_of_nonneg_drift` on the
genuine mixed-boundary space `H¹((0, 1), {0})` (`Γ_η = {1} ≠ ∅`) for pure diffusion. -/
theorem isCoercive_pureDiffusionMixed_unitInterval :
    IsCoercive (advectionDiffusionFormMixed (by decide : 0 < 1)
      isBoundedLipschitzDomain_unitIntervalOpen leftEndpointSet1D
      (pureDiffusionMemLp1D 1)) :=
  isCoercive_advectionDiffusionFormMixed_of_nonneg_drift (by decide : 0 < 1)
    isBoundedLipschitzDomain_unitIntervalOpen
    (by rw [unitIntervalOpen_def, Opens.coe_mk]; exact (convex_ball _ _).isPreconnected)
    surfaceMeasure_leftEndpointSet1D_pos.1 (pureDiffusionMemLp1D 1) zero_lt_one
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) (fun _ ↦ by simp)

/-- Constant smooth divergence-free inflow velocity field `c(x) = -4` on `(0, 1)`. -/
def inflowVelocity1D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 ![-4]

/-- Definitional unfolding of `inflowVelocity1D`. -/
theorem inflowVelocity1D_def :
    inflowVelocity1D = fun _ ↦ WithLp.toLp 2 ![-4] := by rfl

/-- Pointwise evaluation of `inflowVelocity1D`. -/
@[simp, grind =]
theorem inflowVelocity1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    inflowVelocity1D x = WithLp.toLp 2 ![-4] := by rfl

/-- Essential boundedness of the advection–diffusion integrand with `κ = 1` and
`c = inflowVelocity1D` on `unitIntervalOpen`. -/
theorem memLp_inflowUnitInterval :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      (advectionDiffusionMatrix (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) x)
      (inflowVelocity1D x) 0) ⊤
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_advectionDiffusionIntegrand_of_bounds (κ_max := 1) (β := 4) zero_le_one
    aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [inflowVelocity1D, EuclideanSpace.norm_eq])

private lemma coordLinearW1p1D_mem_mixed :
    coordLinearW1p1D ∈ TauCeti.PDE.scalarMixedDirichletSubmodule (by decide : 0 < 1)
      isBoundedLipschitzDomain_unitIntervalOpen leftEndpointSet1D := by
  rw [TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  have htr := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn (by decide : 0 < 1)
    isBoundedLipschitzDomain_unitIntervalOpen
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousOn
    value_coordLinearW1p1D_ae
  filter_upwards [TauCeti.PDE.partialBoundaryTraceL_ae_eq (by decide : 0 < 1)
      isBoundedLipschitzDomain_unitIntervalOpen leftEndpointSet1D coordLinearW1p1D,
    ae_restrict_of_ae htr,
    ae_restrict_mem (measurableSet_singleton leftEndpoint1D)] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, leftEndpoint1D_def]
  rfl

/-- The coordinate function `u(x) = x₀` in the mixed-Dirichlet space `H¹((0, 1), {0})`. -/
def coordMixed1D :
    TauCeti.PDE.scalarMixedDirichletSubmodule (by decide : 0 < 1)
      isBoundedLipschitzDomain_unitIntervalOpen leftEndpointSet1D :=
  ⟨coordLinearW1p1D, coordLinearW1p1D_mem_mixed⟩

/-- **Mixed-boundary inflow counterexample**: on `Ω = (0, 1)` with left Dirichlet boundary
`Γ_D = {0}` and right Neumann boundary `Γ_η = {1} ≠ ∅`, constant diffusivity `κ = 1 > 0`, and
smooth divergence-free inflow velocity `c(x) = -4` (`∇ · c = 0` everywhere), the nonzero function
`coordMixed1D` (`u(x) = x₀`) satisfies `a(u, u) = -1 < 0`, so `advectionDiffusionFormMixed` is not
coercive. -/
theorem not_isCoercive_advectionDiffusionFormMixed_of_inflow :
    ContDiff ℝ (⊤ : ℕ∞) inflowVelocity1D ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      ∑ i : Fin 1, fderiv ℝ inflowVelocity1D x (EuclideanSpace.single i 1) i = 0) ∧
    coordMixed1D ≠ 0 ∧
    advectionDiffusionFormMixed (by decide : 0 < 1)
      isBoundedLipschitzDomain_unitIntervalOpen leftEndpointSet1D memLp_inflowUnitInterval
      coordMixed1D coordMixed1D = -1 ∧
    ¬ IsCoercive (advectionDiffusionFormMixed (by decide : 0 < 1)
      isBoundedLipschitzDomain_unitIntervalOpen leftEndpointSet1D memLp_inflowUnitInterval) := by
  have hval_eval :
      advectionDiffusionFormMixed (by decide : 0 < 1)
        isBoundedLipschitzDomain_unitIntervalOpen leftEndpointSet1D memLp_inflowUnitInterval
        coordMixed1D coordMixed1D = -1 := by
    rw [advectionDiffusionFormMixed_apply, advectionDiffusionForm_apply]
    have hint_ae :
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
          ((1 : ℝ) * ⟪TauCeti.W1p.gradient
              (coordMixed1D : TauCeti.W1p volume unitIntervalOpen 2) x,
            TauCeti.W1p.gradient
              (coordMixed1D : TauCeti.W1p volume unitIntervalOpen 2) x⟫_ℝ +
            ⟪inflowVelocity1D x, TauCeti.W1p.gradient
              (coordMixed1D : TauCeti.W1p volume unitIntervalOpen 2) x⟫_ℝ *
              TauCeti.W1p.value
                (coordMixed1D : TauCeti.W1p volume unitIntervalOpen 2) x) =
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (1 - 4 * x 0) := by
      refine integral_congr_ae ?_
      filter_upwards [value_coordLinearW1p1D_ae, gradient_coordLinearW1p1D_ae] with x hv hg
      change (1 : ℝ) * ⟪TauCeti.W1p.gradient coordLinearW1p1D x,
          TauCeti.W1p.gradient coordLinearW1p1D x⟫_ℝ +
        ⟪inflowVelocity1D x, TauCeti.W1p.gradient coordLinearW1p1D x⟫_ℝ *
          TauCeti.W1p.value coordLinearW1p1D x = 1 - 4 * x 0
      rw [hv, hg, inflowVelocity1D_apply, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_right]
      simp
      ring
    rw [hint_ae, setIntegral_unitIntervalOpen_eq_intervalIntegral]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - 2 * s ^ 2) (1 - 4 * t) t := fun t ↦ by
      have hd := (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).const_mul 2)
      convert hd using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    simpa using hftc.trans (by norm_num)
  have hne : coordMixed1D ≠ 0 := by
    intro h0
    have h := hval_eval
    simp [h0] at h
  refine ⟨contDiff_const, fun x ↦ by rw [inflowVelocity1D_def]; simp, hne, hval_eval, ?_⟩
  rintro ⟨α, hα_pos, hα⟩
  have hle := hα coordMixed1D
  rw [hval_eval] at hle
  have hnonneg : 0 ≤ α * ‖coordMixed1D‖ * ‖coordMixed1D‖ :=
    mul_nonneg (mul_nonneg hα_pos.le (norm_nonneg _)) (norm_nonneg _)
  linarith

end MixedBoundaryCoercivity

/-! ### Section 3: Quadrature Norm, 1D Boundary-Layer Basis, and 2D Tensor Sine Basis -/

section QuadratureAndBasisErrata

/-- For any positive-weight quadrature rule `R`, `discreteNormSq R.nodes R.weights u` is
non-negative for every function `u`. -/
theorem discreteNormSq_nonneg_of_isPositive {n : ℕ} {R : Quadrature.UnitRule n}
    (hpos : R.IsPositive) (u : ℝ → ℝ) :
    0 ≤ discreteNormSq R.nodes R.weights u :=
  discreteNormSq_nonneg R.nodes (fun l ↦ ((Quadrature.UnitRule.isPositive_iff R).mp hpos l).le) u

/-- On the `(M + 1)`-point Gauss–Legendre unit rule `R = Quadrature.gaussLegendreUnitRule M`,
`discreteNormSq R.nodes R.weights` integrates the square of every polynomial of degree at most `M`
on `(0, 1)` with zero quadrature error. -/
theorem discreteNormSq_gaussLegendre_poly_eq_integral (M : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ M) :
    discreteNormSq (Quadrature.gaussLegendreUnitRule M).nodes
      (Quadrature.gaussLegendreUnitRule M).weights (fun x ↦ p.eval x) =
      ∫ x in (0 : ℝ)..1, (p.eval x) ^ 2 := by
  have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule M
  rw [Quadrature.UnitRule.isExactOfDegree_iff] at hexact
  have hdeg : (p ^ 2).natDegree ≤ 2 * M + 1 := by
    have hle := Polynomial.natDegree_pow_le (p := p) (n := 2)
    omega
  rw [discreteNormSq_def]
  simpa [Quadrature.UnitRule.eval_apply, smul_eq_mul, Polynomial.eval_pow]
    using hexact (p ^ 2) hdeg

/-- **Unsquared quadrature sum counterexample on Gauss–Legendre rules**: for every `M : ℕ`, the
`(M + 1)`-point Gauss–Legendre rule `R = Quadrature.gaussLegendreUnitRule M` on `(0, 1)` has
strictly positive weights summing to `1`, yet for `u = fun _ ↦ -1` the literal unsquared sum
`∑ l, R.weights l * u (R.nodes l)` equals `-1 < 0` (hence cannot equal a real squared norm), while
the squared quadrature norm `discreteNormSq R.nodes R.weights u` equals `1 = ∫_0^1 u(x)^2 dx`. -/
theorem unsquared_quadrature_sum_neg_on_gaussLegendre (M : ℕ) :
    let R := Quadrature.gaussLegendreUnitRule M
    let u : ℝ → ℝ := fun _ ↦ -1
    R.IsPositive ∧
    (∑ l : Fin (M + 1), R.weights l = 1) ∧
    (∑ l : Fin (M + 1), R.weights l * u (R.nodes l) = -1) ∧
    (∑ l : Fin (M + 1), R.weights l * u (R.nodes l) < 0) ∧
    discreteNormSq R.nodes R.weights u = 1 ∧
    discreteNormSq R.nodes R.weights u = ∫ x in (0 : ℝ)..1, (u x) ^ 2 := by
  intro R u
  have hpos : R.IsPositive := Quadrature.isPositive_gaussLegendreUnitRule M
  have hsum : ∑ l : Fin (M + 1), R.weights l = 1 :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights
  have hunsquared : ∑ l : Fin (M + 1), R.weights l * u (R.nodes l) = -1 := by
    simp only [u, mul_neg, mul_one, Finset.sum_neg_distrib, hsum]
  have hsquared : discreteNormSq R.nodes R.weights u = 1 := by
    rw [discreteNormSq_def]
    simp only [u, neg_sq, one_pow, mul_one, hsum]
  have hint : ∫ x in (0 : ℝ)..1, (u x) ^ 2 = 1 := by simp [u]
  exact ⟨hpos, hsum, hunsquared, by linarith, hsquared, hsquared.trans hint.symm⟩

/-- Auxiliary boundary-layer exponential term `h(x, n)` parameterized separately by `κ` in the
first exponential and denominator and `K` in the second exponential `exp(c / K * (1 - x))`. -/
def advDiffAuxRaw1D (c κ K : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ n * (Real.exp (c / κ * (1 - x)) - Real.exp (c / κ)) * c +
      (1 - Real.exp (c / K * (1 - x))) * c) /
    (Real.exp (c / κ) - 1)

/-- Definitional unfolding of `advDiffAuxRaw1D`. -/
theorem advDiffAuxRaw1D_def (c κ K : ℝ) (n : ℕ) :
    advDiffAuxRaw1D c κ K n = fun x ↦
      ((-1 : ℝ) ^ n * (Real.exp (c / κ * (1 - x)) - Real.exp (c / κ)) * c +
          (1 - Real.exp (c / K * (1 - x))) * c) /
        (Real.exp (c / κ) - 1) := by rfl

/-- Pointwise evaluation of `advDiffAuxRaw1D`. -/
@[simp, grind =]
theorem advDiffAuxRaw1D_apply (c κ K : ℝ) (n : ℕ) (x : ℝ) :
    advDiffAuxRaw1D c κ K n x =
      ((-1 : ℝ) ^ n * (Real.exp (c / κ * (1 - x)) - Real.exp (c / κ)) * c +
          (1 - Real.exp (c / K * (1 - x))) * c) /
        (Real.exp (c / κ) - 1) := by rfl

/-- Literal 1D advection–diffusion boundary-layer function `Φ_{m+1}(x)` retaining `c / K` in the
second exponential of `advDiffAuxRaw1D c κ K (m + 1) x`. -/
def advDiffBoundaryLayerRaw1D (c κ K : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 *
    (Real.pi * κ * ((m : ℝ) + 1) * Real.sin (Real.pi * ((m : ℝ) + 1) * x) +
      c * Real.cos (Real.pi * ((m : ℝ) + 1) * x) + advDiffAuxRaw1D c κ K (m + 1) x) /
    (Real.pi * ((m : ℝ) + 1) * ((Real.pi * ((m : ℝ) + 1) * κ) ^ 2 + c ^ 2))

/-- Definitional unfolding of `advDiffBoundaryLayerRaw1D`. -/
theorem advDiffBoundaryLayerRaw1D_def (c κ K : ℝ) (m : ℕ) :
    advDiffBoundaryLayerRaw1D c κ K m = fun x ↦
      Real.sqrt 2 *
        (Real.pi * κ * ((m : ℝ) + 1) * Real.sin (Real.pi * ((m : ℝ) + 1) * x) +
          c * Real.cos (Real.pi * ((m : ℝ) + 1) * x) + advDiffAuxRaw1D c κ K (m + 1) x) /
        (Real.pi * ((m : ℝ) + 1) * ((Real.pi * ((m : ℝ) + 1) * κ) ^ 2 + c ^ 2)) := by rfl

/-- Pointwise evaluation of `advDiffBoundaryLayerRaw1D`. -/
@[simp, grind =]
theorem advDiffBoundaryLayerRaw1D_apply (c κ K : ℝ) (m : ℕ) (x : ℝ) :
    advDiffBoundaryLayerRaw1D c κ K m x =
      Real.sqrt 2 *
        (Real.pi * κ * ((m : ℝ) + 1) * Real.sin (Real.pi * ((m : ℝ) + 1) * x) +
          c * Real.cos (Real.pi * ((m : ℝ) + 1) * x) + advDiffAuxRaw1D c κ K (m + 1) x) /
        (Real.pi * ((m : ℝ) + 1) * ((Real.pi * ((m : ℝ) + 1) * κ) ^ 2 + c ^ 2)) := by rfl

/-- Setting `K = κ` in `advDiffBoundaryLayerRaw1D` recovers the canonical boundary-layer basis
function `advDiffBoundaryLayer1D` (which vanishes at both `x = 0` and `x = 1`). -/
@[simp]
theorem advDiffBoundaryLayerRaw1D_same (c κ : ℝ) (m : ℕ) :
    advDiffBoundaryLayerRaw1D c κ κ m = advDiffBoundaryLayer1D c κ m := by
  ext x
  rw [advDiffBoundaryLayerRaw1D_apply, advDiffBoundaryLayer1D_apply,
    advDiffAuxRaw1D_apply, advDiffAux1D_apply]

/-- **1D boundary-layer exponent-mismatch counterexample (`K ≠ κ`)**: whenever `c ≠ 0`, `κ ≠ 0`,
`K ≠ 0`, and `K ≠ κ`, `advDiffBoundaryLayerRaw1D c κ K m 0 ≠ 0`, violating homogeneous Dirichlet
boundary conditions at `x = 0` (whereas `advDiffBoundaryLayer1D_zero_one` vanishes at both `0` and
`1` when `K = κ`). -/
theorem advDiffBoundaryLayerRaw1D_zero_ne_zero {c κ K : ℝ} (hc : c ≠ 0) (hκ : κ ≠ 0)
    (hK : K ≠ 0) (hKκ : K ≠ κ) (m : ℕ) :
    advDiffBoundaryLayerRaw1D c κ K m 0 ≠ 0 := by
  rw [advDiffBoundaryLayerRaw1D_apply, advDiffAuxRaw1D_apply]
  simp only [mul_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_one, zero_add, sub_zero,
    sub_self]
  have hratio_κ : c / κ ≠ 0 := div_ne_zero hc hκ
  have hexp_den : Real.exp (c / κ) - 1 ≠ 0 := fun h ↦
    hratio_κ (Real.exp_injective ((sub_eq_zero.mp h).trans Real.exp_zero.symm))
  have hcomb : c + (1 - Real.exp (c / K)) * c / (Real.exp (c / κ) - 1) =
      c * (Real.exp (c / κ) - Real.exp (c / K)) / (Real.exp (c / κ) - 1) := by
    field_simp [hexp_den]
    ring
  have hratio_ne : c / κ ≠ c / K := fun h ↦ by
    have hmul : c * K = c * κ := (div_eq_div_iff hκ hK).mp h
    exact hKκ (mul_left_cancel₀ hc hmul)
  have hexp_diff : Real.exp (c / κ) - Real.exp (c / K) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hratio_ne (Real.exp_injective h)
  have hnum_ne : c + (1 - Real.exp (c / K)) * c / (Real.exp (c / κ) - 1) ≠ 0 := by
    rw [hcomb]
    exact div_ne_zero (mul_ne_zero hc hexp_diff) hexp_den
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hden_pos : 0 < Real.pi * ((m : ℝ) + 1) *
      ((Real.pi * ((m : ℝ) + 1) * κ) ^ 2 + c ^ 2) :=
    mul_pos (mul_pos Real.pi_pos (by positivity))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc))
  exact div_ne_zero (mul_ne_zero hsqrt_ne hnum_ne) hden_pos.ne'

/-- Literal 100-element family `2 sin((i + 1) π x₀) sin((j + 1) π x₀)` on `EuclideanSpace ℝ (Fin 2)`
repeating the first spatial coordinate `x 0` in both sine factors. -/
def repeatedXSine2D (p : Fin 10 × Fin 10) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.sin ((((p.1 : ℕ) : ℝ) + 1) * Real.pi * x 0) *
    Real.sin ((((p.2 : ℕ) : ℝ) + 1) * Real.pi * x 0)

/-- Definitional unfolding of `repeatedXSine2D`. -/
theorem repeatedXSine2D_def (p : Fin 10 × Fin 10) :
    repeatedXSine2D p = fun x ↦
      2 * Real.sin ((((p.1 : ℕ) : ℝ) + 1) * Real.pi * x 0) *
        Real.sin ((((p.2 : ℕ) : ℝ) + 1) * Real.pi * x 0) := by rfl

/-- Pointwise evaluation of `repeatedXSine2D`. -/
@[simp, grind =]
theorem repeatedXSine2D_apply (p : Fin 10 × Fin 10) (x : EuclideanSpace ℝ (Fin 2)) :
    repeatedXSine2D p x =
      2 * Real.sin ((((p.1 : ℕ) : ℝ) + 1) * Real.pi * x 0) *
        Real.sin ((((p.2 : ℕ) : ℝ) + 1) * Real.pi * x 0) := by rfl

/-- Symmetry of `repeatedXSine2D` under swapping mode indices `(i, j) ↦ (j, i)`. -/
theorem repeatedXSine2D_swap (p : Fin 10 × Fin 10) :
    repeatedXSine2D (p.2, p.1) = repeatedXSine2D p := by
  funext x
  simp only [repeatedXSine2D_apply]
  ring

/-- Explicit index collision `repeatedXSine2D (0, 1) = repeatedXSine2D (1, 0)`. -/
theorem repeatedXSine2D_zero_one_eq_one_zero :
    repeatedXSine2D (0, 1) = repeatedXSine2D (1, 0) :=
  repeatedXSine2D_swap (1, 0)

/-- **Linear dependence of `repeatedXSine2D`**: because swapping distinct mode pairs `(0, 1)` and
`(1, 0)` produces identical functions, `repeatedXSine2D` is not linearly independent over `ℝ` (and
therefore cannot form an orthonormal 100-element basis). -/
theorem not_linearIndependent_repeatedX_sine2D :
    repeatedXSine2D (0, 1) = repeatedXSine2D (1, 0) ∧
    ((0 : Fin 10), (1 : Fin 10)) ≠ (1, 0) ∧
    ¬ LinearIndependent ℝ repeatedXSine2D := by
  have hne : ((0 : Fin 10), (1 : Fin 10)) ≠ (1, 0) := by decide
  refine ⟨repeatedXSine2D_zero_one_eq_one_zero, hne, fun hli ↦ hne ?_⟩
  exact hli.injective repeatedXSine2D_zero_one_eq_one_zero

end QuadratureAndBasisErrata

end Papers.arxiv_2503_04024
