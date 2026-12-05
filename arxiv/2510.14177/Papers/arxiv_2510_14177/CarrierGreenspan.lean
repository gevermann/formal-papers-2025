module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Carrier–Greenspan Transformation and NSWE Inverse Theory on a Finite Sloping Interval

This module formalizes, under standard Lean axioms, the nonlinear shallow water equations (NSWE)
over sloping and piecewise-sloping bathymetry, dimensional scaling equivalence, the
Carrier–Greenspan hodograph transformation (CGT), the universal CGT Jacobian identities and PDE
linearization equivalence, the second-order hodograph wave equation and Bessel radial reduction,
the inverse-function-theorem characterization of non-breaking waves via non-vanishing CGT Jacobian
determinants, shoreline run-up conversions, virtual buoy curve recovery, and smoothness and strict
non-breaking bounds for the four manufactured initial wave profiles from `arXiv:2510.14177`.

## Main declarations

* `Papers.arxiv_2510_14177.slopingBathymetry`, `Papers.arxiv_2510_14177.totalWaterDepth`,
  `Papers.arxiv_2510_14177.piecewiseBathymetry`: sloping and piecewise-sloping bay bathymetry.
* `Papers.arxiv_2510_14177.SolvesDimensionlessNSWEOn`,
  `Papers.arxiv_2510_14177.SolvesDimensionalNSWEOn`,
  `Papers.arxiv_2510_14177.solvesDimensionalNSWEOn_iff`: NSWE systems and scaling equivalence.
* `Papers.arxiv_2510_14177.cgCoord`, `Papers.arxiv_2510_14177.invCgCoord`,
  `Papers.arxiv_2510_14177.cgJacobianDet`, `Papers.arxiv_2510_14177.invCgJacobianDet`:
  forward/inverse CGT maps and Fréchet-derivative Jacobian determinants.
* `Papers.arxiv_2510_14177.SolvesHodographSystemOn`,
  `Papers.arxiv_2510_14177.SolvesHodographWaveEqOn`,
  `Papers.arxiv_2510_14177.cgJacobian_hodograph_identities`,
  `Papers.arxiv_2510_14177.solvesDimensionlessNSWEOn_iff_hodograph`,
  `Papers.arxiv_2510_14177.solvesHodographWaveEqOn_of_system`,
  `Papers.arxiv_2510_14177.invCgJacobianDet_eq_of_hodographSystem`: hodograph linearization,
  second-order wave reduction, and hodograph Jacobian identity.
* `Papers.arxiv_2510_14177.cgCoord_localDiffeo_iff_jacobian_ne_zero`,
  `Papers.arxiv_2510_14177.invCgCoord_localDiffeo_iff_jacobian_ne_zero`: non-breaking local
  diffeomorphism characterization of forward and inverse CGT maps.
* `Papers.arxiv_2510_14177.besselRadialTheta`,
  `Papers.arxiv_2510_14177.solvesHodographWaveEq_iff_besselRadialPDE`: Bessel radial PDE
  reduction under $\sigma = \sigma_L \rho^2$.
* `Papers.arxiv_2510_14177.shorelineTau`, `Papers.arxiv_2510_14177.shorelinePsiFromRunup`,
  `Papers.arxiv_2510_14177.shoreline_cg_of_nswe`,
  `Papers.arxiv_2510_14177.shoreline_cg_of_hodograph`: shoreline run-up conversions.
* `Papers.arxiv_2510_14177.IsBuoyCurveAt`,
  `Papers.arxiv_2510_14177.buoyCurve_minimizes_residual`,
  `Papers.arxiv_2510_14177.existsUnique_buoyCurve_of_contraction`,
  `Papers.arxiv_2510_14177.buoyTrace_from_hodograph`: virtual buoy curve $\Gamma$ at $x = L$.
* `Papers.arxiv_2510_14177.initialNWave`, `Papers.arxiv_2510_14177.initialSoliton`,
  `Papers.arxiv_2510_14177.initialGauss`, `Papers.arxiv_2510_14177.initialTwoBumps`:
  manufactured initial profiles with smoothness, nontriviality, and $1 + \eta_0'(x) > 0$ bounds.

## Source correspondence

* `\label{eq:SWE}`,
  `\label{icond}`: `slopingBathymetry`, `piecewiseBathymetry`, `SolvesDimensionlessNSWEOn`,
  `SolvesDimensionalNSWEOn`, `solvesDimensionalNSWEOn_iff`.
* `\label{CG}`, Section 5:
  `cgCoord`, `invCgCoord`, `cgJacobianDet`, `invCgJacobianDet`, `cgJacobian_hodograph_identities`,
  `solvesDimensionlessNSWEOn_iff_hodograph`, `solvesHodographWaveEqOn_of_system`,
  `invCgJacobianDet_eq_of_hodographSystem`, `cgCoord_localDiffeo_iff_jacobian_ne_zero`,
  `invCgCoord_localDiffeo_iff_jacobian_ne_zero`, `hodograph_zero_initial`.
* `\label{bessel}`, Section 2.1:
  `besselRadialTheta`, `solvesHodographWaveEq_iff_besselRadialPDE`, `shoreline_cg_of_nswe`,
  `shoreline_cg_of_hodograph`, `IsBuoyCurveAt`, `existsUnique_buoyCurve_of_contraction`,
  `buoyTrace_from_hodograph`, `initialNWave`, `initialSoliton`, `initialGauss`, `initialTwoBumps`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology NNReal ContDiff

namespace Papers.arxiv_2510_14177

/-! ### Private Calculus and Linear-Algebra Helpers on `ℝ × ℝ` -/

private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_fst_of_uncurry {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, t)) :
    HasDerivAt (fun x' ↦ F x' t) (fderiv ℝ (Function.uncurry F) (x, t) (1, 0)) x := by
  have hslice : HasDerivAt (fun x' : ℝ ↦ (x', t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hF.hasFDerivAt.comp_hasDerivAt x hslice

private lemma hasDerivAt_snd_of_uncurry {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, t)) :
    HasDerivAt (fun t' ↦ F x t') (fderiv ℝ (Function.uncurry F) (x, t) (0, 1)) t := by
  have hslice : HasDerivAt (fun t' : ℝ ↦ (x, t')) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hF.hasFDerivAt.comp_hasDerivAt t hslice

private lemma deriv_fst_eq_fderiv {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, t)) :
    deriv (fun x' ↦ F x' t) x = fderiv ℝ (Function.uncurry F) (x, t) (1, 0) :=
  (hasDerivAt_fst_of_uncurry hF).deriv

private lemma deriv_snd_eq_fderiv {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, t)) :
    deriv (fun t' ↦ F x t') t = fderiv ℝ (Function.uncurry F) (x, t) (0, 1) :=
  (hasDerivAt_snd_of_uncurry hF).deriv

private lemma fderiv_uncurry_apply {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, t)) (v : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry F) (x, t) v =
      v.1 * deriv (fun x' ↦ F x' t) x + v.2 * deriv (fun t' ↦ F x t') t := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [deriv_fst_eq_fderiv hF, deriv_snd_eq_fderiv hF]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

private lemma hasFDerivAt_sq_half {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F q) :
    HasFDerivAt (fun p ↦ F p ^ 2 / 2) (F q • fderiv ℝ F q) q := by
  have hmul := (hF.hasFDerivAt.fun_mul hF.hasFDerivAt).mul_const (2 : ℝ)⁻¹
  have hfun : (fun p ↦ F p * F p * (2 : ℝ)⁻¹) = fun p ↦ F p ^ 2 / 2 := funext fun _ ↦ by ring
  have hlin : (2 : ℝ)⁻¹ • (F q • fderiv ℝ F q + F q • fderiv ℝ F q) = F q • fderiv ℝ F q :=
    ContinuousLinearMap.ext fun _ ↦ by simp only [smul_apply, add_apply, smul_eq_mul]; ring
  rwa [hfun, hlin] at hmul

private lemma deriv_scale_mul {g : ℝ → ℝ} {c a z : ℝ} (hg : DifferentiableAt ℝ g (a * z)) :
    deriv (fun z' ↦ c * g (a * z')) z = c * a * deriv g (a * z) := by
  have hlin : HasDerivAt (fun z' : ℝ ↦ a * z') a z := by simpa using (hasDerivAt_id z).const_mul a
  have hd := ((hg.hasDerivAt.hasFDerivAt.comp_hasDerivAt z hlin).const_mul c).deriv
  dsimp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hd
  rw [hd]; ring

@[simps]
private def finTwoProdEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ![p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma det_prod_linearMap (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det A = (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map finTwoProdEquiv
  have hb0 : b 0 = (1, 0) := by simp [b, Pi.basisFun_apply]
  have hb1 : b 1 = (0, 1) := by simp [b, Pi.basisFun_apply]
  have hrepr0 : ∀ p : ℝ × ℝ, b.repr p 0 = p.1 := fun p ↦ by simp [b]
  have hrepr1 : ∀ p : ℝ × ℝ, b.repr p 1 = p.2 := fun p ↦ by simp [b]
  rw [← LinearMap.det_toMatrix b A, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, hrepr0, hrepr1]

private lemma localDiffeo_iff_det_fderiv_ne_zero {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 F p) :
    LinearMap.det (fderiv ℝ F p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ≠ 0 ↔
      ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
        p ∈ e.source ∧ EqOn e F e.source ∧ DifferentiableAt ℝ e.symm (F p) := by
  constructor
  · intro hdet
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ F p
    have hker : LinearMap.ker (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = ⊥ := by
      by_contra hne; exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
    have hinj : Function.Injective (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := LinearMap.ker_eq_bot.mp hker
    have hbij : Function.Bijective (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let le : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (LinearEquiv.ofBijective (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) hbij).toContinuousLinearEquiv
    have hle : (le : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := ContinuousLinearMap.ext fun _ ↦ rfl
    have hf' : HasFDerivAt F (le : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
      rw [hle]; exact (hF.differentiableAt one_ne_zero).hasFDerivAt
    have hstrict := hF.hasStrictFDerivAt hf' one_ne_zero
    exact ⟨hstrict.toOpenPartialHomeomorph F, hstrict.mem_toOpenPartialHomeomorph_source,
      fun _ _ ↦ rfl, hstrict.to_localInverse.differentiableAt⟩
  · rintro ⟨e, hp, heq, hsymm⟩
    have hev : (e.symm ∘ F) =ᶠ[𝓝 p] id := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      simp [Function.comp_apply, (heq hq).symm, e.left_inv hq]
    have hcomp := fderiv_comp p hsymm (hF.differentiableAt one_ne_zero)
    have hid : fderiv ℝ (e.symm ∘ F) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      hev.fderiv_eq.trans (hasFDerivAt_id p).fderiv
    have hlin :
        ((fderiv ℝ e.symm (F p) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp
          (fderiv ℝ F p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = LinearMap.id :=
      LinearMap.ext fun v ↦ by
        simpa [hcomp] using congr_arg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ T v) hid
    have hmul :
        LinearMap.det (fderiv ℝ e.symm (F p) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) *
          LinearMap.det (fderiv ℝ F p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
      rw [← LinearMap.det_comp, hlin, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one hmul

/-! ### 1. Bathymetry, Nonlinear Shallow Water Equations, and Dimensional Scaling -/

/-- Dimensionless uniformly sloping plane beach bathymetry $h(x) = x$. -/
def slopingBathymetry (x : ℝ) : ℝ := x

@[simp, grind =]
theorem slopingBathymetry_apply (x : ℝ) : slopingBathymetry x = x := by rfl

/-- Total perturbed water depth $H(x, t) = h(x) + \eta(x, t)$ over the uniformly sloping beach. -/
def totalWaterDepth (η : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := slopingBathymetry x + η x t

@[simp, grind =]
theorem totalWaterDepth_apply (η : ℝ → ℝ → ℝ) (x t : ℝ) :
    totalWaterDepth η x t = x + η x t := by rfl

/-- Dimensionless piecewise-sloping bathymetry equal to $x$ on $(-\infty, L]$ and constant $L$
on $(L, +\infty)$, modeling a sloping nearshore bay joined at $x = L$ to a flat ocean floor. -/
def piecewiseBathymetry (L x : ℝ) : ℝ := if x ≤ L then x else L

theorem piecewiseBathymetry_def (L x : ℝ) :
    piecewiseBathymetry L x = if x ≤ L then x else L := by rfl

/-- On $(-\infty, L]$, `piecewiseBathymetry L` equals $x$. -/
theorem piecewiseBathymetry_of_le {L x : ℝ} (hx : x ≤ L) :
    piecewiseBathymetry L x = x := by simp [piecewiseBathymetry, hx]

/-- On $[L, +\infty)$, `piecewiseBathymetry L` equals the constant flat depth $L$. -/
theorem piecewiseBathymetry_of_ge {L x : ℝ} (hx : L ≤ x) :
    piecewiseBathymetry L x = L := by
  unfold piecewiseBathymetry; split_ifs with h; exacts [le_antisymm h hx, rfl]

/-- The piecewise-sloping bathymetry profile is continuous across the junction $x = L$. -/
theorem continuous_piecewiseBathymetry (L : ℝ) : Continuous (piecewiseBathymetry L) := by
  rw [show piecewiseBathymetry L = fun x ↦ min x L from funext fun x ↦ (min_def x L).symm]
  exact continuous_id.min continuous_const

/-- On $(-\infty, L]$, `piecewiseBathymetry L` agrees with `slopingBathymetry`. -/
theorem piecewiseBathymetry_eq_slopingBathymetry_on_Iic (L : ℝ) :
    EqOn (piecewiseBathymetry L) slopingBathymetry (Iic L) :=
  fun _ hx ↦ piecewiseBathymetry_of_le hx

/-- On $[L, +\infty)$, `piecewiseBathymetry L` agrees with the constant depth $L$. -/
theorem piecewiseBathymetry_eq_const_on_Ici (L : ℝ) :
    EqOn (piecewiseBathymetry L) (fun _ ↦ L) (Ici L) :=
  fun _ hx ↦ piecewiseBathymetry_of_ge hx

/-- Classical solution predicate for the dimensionless nonlinear shallow water equations (NSWE)
over the sloping beach $h(x) = x$ on a space-time domain $\Omega \subseteq \mathbb{R}^2$. -/
def SolvesDimensionlessNSWEOn (η u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry η) p ∧
    DifferentiableAt ℝ (Function.uncurry u) p) ∧
  ∀ x t, (x, t) ∈ Ω →
    (deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
      (x + η x t) * deriv (fun x' ↦ u x' t) x = 0) ∧
    (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
      deriv (fun x' ↦ η x' t) x = 0)

theorem solvesDimensionlessNSWEOn_def (η u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SolvesDimensionlessNSWEOn η u Ω ↔
      (∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry η) p ∧
        DifferentiableAt ℝ (Function.uncurry u) p) ∧
      ∀ x t, (x, t) ∈ Ω →
        (deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
          (x + η x t) * deriv (fun x' ↦ u x' t) x = 0) ∧
        (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
          deriv (fun x' ↦ η x' t) x = 0) := by rfl

/-- Classical solution predicate for the dimensional nonlinear shallow water equations over a
plane beach of slope $\alpha$ under gravitational acceleration $g$ on $\Omega$. -/
def SolvesDimensionalNSWEOn (α g : ℝ) (ηDim uDim : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry ηDim) p ∧
    DifferentiableAt ℝ (Function.uncurry uDim) p) ∧
  ∀ xTilde tTilde, (xTilde, tTilde) ∈ Ω →
    (deriv (fun t' ↦ ηDim xTilde t') tTilde +
      uDim xTilde tTilde * deriv (fun x' ↦ α * x' + ηDim x' tTilde) xTilde +
      (α * xTilde + ηDim xTilde tTilde) * deriv (fun x' ↦ uDim x' tTilde) xTilde = 0) ∧
    (deriv (fun t' ↦ uDim xTilde t') tTilde +
      uDim xTilde tTilde * deriv (fun x' ↦ uDim x' tTilde) xTilde +
      g * deriv (fun x' ↦ ηDim x' tTilde) xTilde = 0)

theorem solvesDimensionalNSWEOn_def (α g : ℝ) (ηDim uDim : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SolvesDimensionalNSWEOn α g ηDim uDim Ω ↔
      (∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry ηDim) p ∧
        DifferentiableAt ℝ (Function.uncurry uDim) p) ∧
      ∀ xTilde tTilde, (xTilde, tTilde) ∈ Ω →
        (deriv (fun t' ↦ ηDim xTilde t') tTilde +
          uDim xTilde tTilde * deriv (fun x' ↦ α * x' + ηDim x' tTilde) xTilde +
          (α * xTilde + ηDim xTilde tTilde) * deriv (fun x' ↦ uDim x' tTilde) xTilde = 0) ∧
        (deriv (fun t' ↦ uDim xTilde t') tTilde +
          uDim xTilde tTilde * deriv (fun x' ↦ uDim x' tTilde) xTilde +
          g * deriv (fun x' ↦ ηDim x' tTilde) xTilde = 0) := by rfl

/-- Dimensional space-time coordinate map
$(\tilde{x}, \tilde{t}) = ((H_0 / \alpha) x,\ \sqrt{H_0 / g}\, t / \alpha)$. -/
def dimensionalCoord (H₀ α g : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((H₀ / α) * p.1, Real.sqrt (H₀ / g) * p.2 / α)

@[simp, grind =]
theorem dimensionalCoord_fst (H₀ α g : ℝ) (p : ℝ × ℝ) :
    (dimensionalCoord H₀ α g p).1 = (H₀ / α) * p.1 := by rfl

@[simp, grind =]
theorem dimensionalCoord_snd (H₀ α g : ℝ) (p : ℝ × ℝ) :
    (dimensionalCoord H₀ α g p).2 = Real.sqrt (H₀ / g) * p.2 / α := by rfl

/-- Dimensional wave displacement $\tilde{\eta}(\tilde{x}, \tilde{t}) = H_0 \eta(x, t)$. -/
def dimensionalEta (H₀ α g : ℝ) (η : ℝ → ℝ → ℝ) (xTilde tTilde : ℝ) : ℝ :=
  H₀ * η ((α / H₀) * xTilde) (α * tTilde / Real.sqrt (H₀ / g))

theorem dimensionalEta_def (H₀ α g : ℝ) (η : ℝ → ℝ → ℝ) (xTilde tTilde : ℝ) :
    dimensionalEta H₀ α g η xTilde tTilde =
      H₀ * η ((α / H₀) * xTilde) (α * tTilde / Real.sqrt (H₀ / g)) := by rfl

/-- Dimensional depth-averaged velocity
$\tilde{u}(\tilde{x}, \tilde{t}) = \sqrt{H_0 g}\, u(x, t)$. -/
def dimensionalVel (H₀ α g : ℝ) (u : ℝ → ℝ → ℝ) (xTilde tTilde : ℝ) : ℝ :=
  Real.sqrt (H₀ * g) * u ((α / H₀) * xTilde) (α * tTilde / Real.sqrt (H₀ / g))

theorem dimensionalVel_def (H₀ α g : ℝ) (u : ℝ → ℝ → ℝ) (xTilde tTilde : ℝ) :
    dimensionalVel H₀ α g u xTilde tTilde =
      Real.sqrt (H₀ * g) * u ((α / H₀) * xTilde) (α * tTilde / Real.sqrt (H₀ / g)) := by rfl

/-- Evaluating `dimensionalEta` at `dimensionalCoord H₀ α g (x, t)` recovers $H_0 \eta(x, t)$
for $H_0 > 0$, $\alpha > 0$, and $g > 0$. -/
theorem dimensionalEta_at_dimensionalCoord {H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α) (hg : 0 < g)
    (η : ℝ → ℝ → ℝ) (x t : ℝ) :
    dimensionalEta H₀ α g η (dimensionalCoord H₀ α g (x, t)).1
      (dimensionalCoord H₀ α g (x, t)).2 = H₀ * η x t := by
  have hsqrt : Real.sqrt (H₀ / g) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hH₀ hg)).ne'
  rw [dimensionalEta_def, dimensionalCoord_fst, dimensionalCoord_snd,
    show (α / H₀) * ((H₀ / α) * x) = x by field_simp [hH₀.ne', hα.ne'],
    show α * (Real.sqrt (H₀ / g) * t / α) / Real.sqrt (H₀ / g) = t by field_simp [hα.ne', hsqrt]]

/-- Evaluating `dimensionalVel` at `dimensionalCoord H₀ α g (x, t)` recovers
$\sqrt{H_0 g}\, u(x, t)$ for $H_0 > 0$, $\alpha > 0$, and $g > 0$. -/
theorem dimensionalVel_at_dimensionalCoord {H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α) (hg : 0 < g)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dimensionalVel H₀ α g u (dimensionalCoord H₀ α g (x, t)).1
      (dimensionalCoord H₀ α g (x, t)).2 = Real.sqrt (H₀ * g) * u x t := by
  have hsqrt : Real.sqrt (H₀ / g) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hH₀ hg)).ne'
  rw [dimensionalVel_def, dimensionalCoord_fst, dimensionalCoord_snd,
    show (α / H₀) * ((H₀ / α) * x) = x by field_simp [hH₀.ne', hα.ne'],
    show α * (Real.sqrt (H₀ / g) * t / α) / Real.sqrt (H₀ / g) = t by field_simp [hα.ne', hsqrt]]

private lemma differentiableAt_rescaled {H₀ α g c : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α)
    (hg : 0 < g) (hc : c ≠ 0) (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (Function.uncurry F) p ↔
      DifferentiableAt ℝ
        (fun q : ℝ × ℝ ↦ c * F ((α / H₀) * q.1) (α * q.2 / Real.sqrt (H₀ / g)))
        (dimensionalCoord H₀ α g p) := by
  have hsqrt : Real.sqrt (H₀ / g) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hH₀ hg)).ne'
  let invC : ℝ × ℝ → ℝ × ℝ := fun q ↦ ((α / H₀) * q.1, α * q.2 / Real.sqrt (H₀ / g))
  have hleft : invC (dimensionalCoord H₀ α g p) = p := by
    ext
    · simp only [invC, dimensionalCoord_fst]; field_simp [hH₀.ne', hα.ne']
    · simp only [invC, dimensionalCoord_snd]; field_simp [hα.ne', hsqrt]
  have hdiff_inv : DifferentiableAt ℝ invC (dimensionalCoord H₀ α g p) :=
    (differentiableAt_fst.const_mul (α / H₀)).prodMk
      (by simpa [div_eq_mul_inv, mul_assoc] using
        (differentiableAt_snd.const_mul α).mul_const (Real.sqrt (H₀ / g))⁻¹)
  have hdiff_fwd : DifferentiableAt ℝ (dimensionalCoord H₀ α g) p :=
    (differentiableAt_fst.const_mul (H₀ / α)).prodMk
      (by simpa [div_eq_mul_inv] using
        (differentiableAt_snd.const_mul (Real.sqrt (H₀ / g))).mul_const α⁻¹)
  constructor
  · intro h
    have h1 : DifferentiableAt ℝ (Function.uncurry F) (invC (dimensionalCoord H₀ α g p)) := by
      rwa [hleft]
    exact (DifferentiableAt.comp (dimensionalCoord H₀ α g p) h1 hdiff_inv).const_mul c
  · intro h
    have hcomp := (DifferentiableAt.comp p h hdiff_fwd).const_mul c⁻¹
    have heq : (fun y : ℝ × ℝ ↦ c⁻¹ *
        ((fun q : ℝ × ℝ ↦ c * F ((α / H₀) * q.1) (α * q.2 / Real.sqrt (H₀ / g))) ∘
          dimensionalCoord H₀ α g) y) = Function.uncurry F := by
      ext ⟨x, t⟩
      have hx : (α / H₀) * ((H₀ / α) * x) = x := by field_simp [hH₀.ne', hα.ne']
      have ht : α * (Real.sqrt (H₀ / g) * t / α) / Real.sqrt (H₀ / g) = t := by
        field_simp [hα.ne', hsqrt]
      simp only [Function.comp_apply, dimensionalCoord_fst, dimensionalCoord_snd, hx, ht,
        Function.uncurry_apply_pair]
      field_simp [hc]
    rwa [heq] at hcomp

/-- Two-way equivalence between the dimensionless NSWE on $\Omega$ and the dimensional NSWE on the
rescaled domain `dimensionalCoord H₀ α g '' Ω` for $H_0 > 0$, $\alpha > 0$, and $g > 0$. -/
theorem solvesDimensionalNSWEOn_iff {H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α) (hg : 0 < g)
    (η u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SolvesDimensionlessNSWEOn η u Ω ↔
      SolvesDimensionalNSWEOn α g (dimensionalEta H₀ α g η) (dimensionalVel H₀ α g u)
        (dimensionalCoord H₀ α g '' Ω) := by
  have hsqrt : 0 < Real.sqrt (H₀ / g) := Real.sqrt_pos.mpr (div_pos hH₀ hg)
  have hsqrt_prod : 0 < Real.sqrt (H₀ * g) := Real.sqrt_pos.mpr (mul_pos hH₀ hg)
  have hsqrt_mul : Real.sqrt (H₀ / g) * Real.sqrt (H₀ * g) = H₀ := by
    rw [← Real.sqrt_mul (div_pos hH₀ hg).le,
      show (H₀ / g) * (H₀ * g) = H₀ ^ 2 by field_simp [hg.ne'], Real.sqrt_sq hH₀.le]
  have hsqrt_g : Real.sqrt (H₀ / g) * g = Real.sqrt (H₀ * g) := by
    calc Real.sqrt (H₀ / g) * g
      _ = Real.sqrt (H₀ / g) * Real.sqrt (g ^ 2) := by rw [Real.sqrt_sq hg.le]
      _ = Real.sqrt ((H₀ / g) * g ^ 2) := (Real.sqrt_mul (div_pos hH₀ hg).le (g ^ 2)).symm
      _ = Real.sqrt (H₀ * g) := by congr 1; field_simp [hg.ne']
  have hsq_prod : Real.sqrt (H₀ * g) * Real.sqrt (H₀ * g) = H₀ * g :=
    Real.mul_self_sqrt (mul_pos hH₀ hg).le
  have hDiffEta := differentiableAt_rescaled hH₀ hα hg hH₀.ne' η
  have hDiffVel := differentiableAt_rescaled hH₀ hα hg hsqrt_prod.ne' u
  have hScaleEqs : ∀ x t : ℝ,
      DifferentiableAt ℝ (Function.uncurry η) (x, t) →
      DifferentiableAt ℝ (Function.uncurry u) (x, t) →
      let q := dimensionalCoord H₀ α g (x, t)
      ((deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
          (x + η x t) * deriv (fun x' ↦ u x' t) x = 0) ∧
        (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
          deriv (fun x' ↦ η x' t) x = 0)) ↔
      ((deriv (fun t' ↦ dimensionalEta H₀ α g η q.1 t') q.2 +
          dimensionalVel H₀ α g u q.1 q.2 *
            deriv (fun x' ↦ α * x' + dimensionalEta H₀ α g η x' q.2) q.1 +
          (α * q.1 + dimensionalEta H₀ α g η q.1 q.2) *
            deriv (fun x' ↦ dimensionalVel H₀ α g u x' q.2) q.1 = 0) ∧
        (deriv (fun t' ↦ dimensionalVel H₀ α g u q.1 t') q.2 +
          dimensionalVel H₀ α g u q.1 q.2 *
            deriv (fun x' ↦ dimensionalVel H₀ α g u x' q.2) q.1 +
          g * deriv (fun x' ↦ dimensionalEta H₀ α g η x' q.2) q.1 = 0)) := by
    intro x t hη hu q
    let ct := α / Real.sqrt (H₀ / g)
    have hqx : (α / H₀) * q.1 = x := by
      simp only [q, dimensionalCoord_fst]; field_simp [hH₀.ne', hα.ne']
    have hqt : ct * q.2 = t := by
      simp only [ct, q, dimensionalCoord_snd]; field_simp [hα.ne', hsqrt.ne']
    have hqt' : ∀ t' : ℝ, α * t' / Real.sqrt (H₀ / g) = ct * t' := fun _ ↦ by dsimp [ct]; ring
    have hαq : α * q.1 = H₀ * x := by simp only [q, dimensionalCoord_fst]; field_simp [hα.ne']
    have hηx := (hasDerivAt_fst_of_uncurry hη).differentiableAt
    have hηt := (hasDerivAt_snd_of_uncurry hη).differentiableAt
    have hux := (hasDerivAt_fst_of_uncurry hu).differentiableAt
    have hut := (hasDerivAt_snd_of_uncurry hu).differentiableAt
    have hd_ηt : deriv (fun t' ↦ dimensionalEta H₀ α g η q.1 t') q.2 =
        H₀ * ct * deriv (fun t' ↦ η x t') t := by
      rw [show (fun t' ↦ dimensionalEta H₀ α g η q.1 t') = fun t' ↦ H₀ * η x (ct * t') from
        funext fun t' ↦ by simp only [dimensionalEta_def, hqx, hqt' t'],
        deriv_scale_mul (by rwa [hqt]), hqt]
    have hd_ut : deriv (fun t' ↦ dimensionalVel H₀ α g u q.1 t') q.2 =
        Real.sqrt (H₀ * g) * ct * deriv (fun t' ↦ u x t') t := by
      rw [show (fun t' ↦ dimensionalVel H₀ α g u q.1 t') =
        fun t' ↦ Real.sqrt (H₀ * g) * u x (ct * t') from
        funext fun t' ↦ by simp only [dimensionalVel_def, hqx, hqt' t'],
        deriv_scale_mul (by rwa [hqt]), hqt]
    have hd_ηx : deriv (fun x' ↦ dimensionalEta H₀ α g η x' q.2) q.1 =
        α * deriv (fun x' ↦ η x' t) x := by
      rw [show (fun x' ↦ dimensionalEta H₀ α g η x' q.2) =
        fun x' ↦ H₀ * (fun s ↦ η s t) ((α / H₀) * x') from
        funext fun x' ↦ by simp only [dimensionalEta_def, hqt' q.2, hqt],
        deriv_scale_mul (g := fun s ↦ η s t) (by rwa [hqx]), hqx]
      field_simp [hH₀.ne']
    have hd_totx : deriv (fun x' ↦ α * x' + dimensionalEta H₀ α g η x' q.2) q.1 =
        α * deriv (fun x' ↦ x' + η x' t) x := by
      rw [show (fun x' ↦ α * x' + dimensionalEta H₀ α g η x' q.2) =
        fun x' ↦ H₀ * ((fun s ↦ s + η s t) ((α / H₀) * x')) from funext fun x' ↦ by
          simp only [dimensionalEta_def, hqt' q.2, hqt]; field_simp [hH₀.ne'],
        deriv_scale_mul (g := fun s ↦ s + η s t) (by rw [hqx]; exact differentiableAt_id.add hηx),
        hqx]
      field_simp [hH₀.ne']
    have hd_ux : deriv (fun x' ↦ dimensionalVel H₀ α g u x' q.2) q.1 =
        Real.sqrt (H₀ * g) * (α / H₀) * deriv (fun x' ↦ u x' t) x := by
      rw [show (fun x' ↦ dimensionalVel H₀ α g u x' q.2) =
        fun x' ↦ Real.sqrt (H₀ * g) * (fun s ↦ u s t) ((α / H₀) * x') from
        funext fun x' ↦ by simp only [dimensionalVel_def, hqt' q.2, hqt],
        deriv_scale_mul (g := fun s ↦ u s t) (by rwa [hqx]), hqx]
    rw [hd_ηt, hd_ut, hd_ηx, hd_totx, hd_ux,
      dimensionalEta_at_dimensionalCoord hH₀ hα hg η x t,
      dimensionalVel_at_dimensionalCoord hH₀ hα hg u x t, hαq]
    have hc1 : H₀ * ct = α * Real.sqrt (H₀ * g) := by
      calc H₀ * ct
        _ = (Real.sqrt (H₀ / g) * Real.sqrt (H₀ * g)) * (α / Real.sqrt (H₀ / g)) := by
          rw [hsqrt_mul]
        _ = α * Real.sqrt (H₀ * g) := by field_simp [hsqrt.ne']
    have hc2 : (H₀ * x + H₀ * η x t) * (Real.sqrt (H₀ * g) * (α / H₀)) =
        (α * Real.sqrt (H₀ * g)) * (x + η x t) := by field_simp [hH₀.ne']
    have hc3 : Real.sqrt (H₀ * g) * ct = α * g := by
      calc Real.sqrt (H₀ * g) * ct
        _ = (Real.sqrt (H₀ / g) * g) * (α / Real.sqrt (H₀ / g)) := by rw [hsqrt_g]
        _ = α * g := by field_simp [hsqrt.ne']
    have hc4 : Real.sqrt (H₀ * g) * u x t * (Real.sqrt (H₀ * g) * (α / H₀)) =
        (α * g) * u x t := by
      calc Real.sqrt (H₀ * g) * u x t * (Real.sqrt (H₀ * g) * (α / H₀))
        _ = (Real.sqrt (H₀ * g) * Real.sqrt (H₀ * g)) * (α / H₀) * u x t := by ring
        _ = (H₀ * g) * (α / H₀) * u x t := by rw [hsq_prod]
        _ = (α * g) * u x t := by field_simp [hH₀.ne']
    have hmass_eq :
        H₀ * ct * deriv (fun t' ↦ η x t') t +
          Real.sqrt (H₀ * g) * u x t * (α * deriv (fun x' ↦ x' + η x' t) x) +
          (H₀ * x + H₀ * η x t) * (Real.sqrt (H₀ * g) * (α / H₀) * deriv (fun x' ↦ u x' t) x) =
        (α * Real.sqrt (H₀ * g)) *
          (deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
            (x + η x t) * deriv (fun x' ↦ u x' t) x) := by
      linear_combination deriv (fun t' ↦ η x t') t * hc1 + deriv (fun x' ↦ u x' t) x * hc2
    have hmom_eq :
        Real.sqrt (H₀ * g) * ct * deriv (fun t' ↦ u x t') t +
          Real.sqrt (H₀ * g) * u x t * (Real.sqrt (H₀ * g) * (α / H₀) * deriv (fun x' ↦ u x' t) x) +
          g * (α * deriv (fun x' ↦ η x' t) x) =
        (α * g) *
          (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
            deriv (fun x' ↦ η x' t) x) := by
      linear_combination deriv (fun t' ↦ u x t') t * hc3 + deriv (fun x' ↦ u x' t) x * hc4
    rw [hmass_eq, hmom_eq, mul_eq_zero_iff_left (mul_pos hα hsqrt_prod).ne',
      mul_eq_zero_iff_left (mul_pos hα hg).ne']
  constructor
  · rintro ⟨hDiff, hPDE⟩
    refine ⟨?_, fun xTilde tTilde ⟨⟨x, t⟩, hp, hqeq⟩ ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(hDiffEta p).mp (hDiff p hp).1, (hDiffVel p).mp (hDiff p hp).2⟩
    · have hxT : (dimensionalCoord H₀ α g (x, t)).1 = xTilde := congr_arg Prod.fst hqeq
      have htT : (dimensionalCoord H₀ α g (x, t)).2 = tTilde := congr_arg Prod.snd hqeq
      rw [← hxT, ← htT]
      exact (hScaleEqs x t (hDiff (x, t) hp).1 (hDiff (x, t) hp).2).mp (hPDE x t hp)
  · rintro ⟨hDiff, hPDE⟩
    have hDiff0 : ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry η) p ∧
        DifferentiableAt ℝ (Function.uncurry u) p := fun p hp ↦
      ⟨(hDiffEta p).mpr (hDiff (dimensionalCoord H₀ α g p) ⟨p, hp, rfl⟩).1,
        (hDiffVel p).mpr (hDiff (dimensionalCoord H₀ α g p) ⟨p, hp, rfl⟩).2⟩
    exact ⟨hDiff0, fun x t hp ↦
      (hScaleEqs x t (hDiff0 (x, t) hp).1 (hDiff0 (x, t) hp).2).mpr
        (hPDE _ _ ⟨(x, t), hp, rfl⟩)⟩

/-! ### 2. Carrier–Greenspan Transformation, Hodograph Linearization & Wave-Breaking Criterion -/

/-- Forward Carrier–Greenspan coordinate map
$(\sigma, \tau) = (x + \eta(x, t),\ t - u(x, t))$. -/
def cgCoord (η u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + η p.1 p.2, p.2 - u p.1 p.2)

@[simp, grind =]
theorem cgCoord_fst (η u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    (cgCoord η u p).1 = p.1 + η p.1 p.2 := by rfl

@[simp, grind =]
theorem cgCoord_snd (η u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    (cgCoord η u p).2 = p.2 - u p.1 p.2 := by rfl

/-- Forward Carrier–Greenspan hodograph velocity value $\varphi(\sigma, \tau) = u(x, t)$. -/
def cgPhiVal (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := u x t

@[simp, grind =]
theorem cgPhiVal_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) : cgPhiVal u x t = u x t := by rfl

/-- Forward Carrier–Greenspan hodograph potential value
$\psi(\sigma, \tau) = \eta(x, t) + u(x, t)^2 / 2$. -/
def cgPsiVal (η u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := η x t + (u x t) ^ 2 / 2

@[simp, grind =]
theorem cgPsiVal_apply (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    cgPsiVal η u x t = η x t + (u x t) ^ 2 / 2 := by rfl

/-- Inverse Carrier–Greenspan coordinate map
$(x, t) = (\sigma - \psi(\sigma, \tau) + \varphi(\sigma, \tau)^2 / 2,\
\tau + \varphi(\sigma, \tau))$. -/
def invCgCoord (φ ψ : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - ψ q.1 q.2 + (φ q.1 q.2) ^ 2 / 2, q.2 + φ q.1 q.2)

@[simp, grind =]
theorem invCgCoord_fst (φ ψ : ℝ → ℝ → ℝ) (q : ℝ × ℝ) :
    (invCgCoord φ ψ q).1 = q.1 - ψ q.1 q.2 + (φ q.1 q.2) ^ 2 / 2 := by rfl

@[simp, grind =]
theorem invCgCoord_snd (φ ψ : ℝ → ℝ → ℝ) (q : ℝ × ℝ) :
    (invCgCoord φ ψ q).2 = q.2 + φ q.1 q.2 := by rfl

/-- Inverse Carrier–Greenspan wave displacement formula
$\eta = \psi(\sigma, \tau) - \varphi(\sigma, \tau)^2 / 2$. -/
def invCgEta (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ := ψ σ τ - (φ σ τ) ^ 2 / 2

@[simp, grind =]
theorem invCgEta_apply (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    invCgEta φ ψ σ τ = ψ σ τ - (φ σ τ) ^ 2 / 2 := by rfl

/-- Inverse Carrier–Greenspan depth-averaged velocity formula $u = \varphi(\sigma, \tau)$. -/
def invCgVel (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ := φ σ τ

@[simp, grind =]
theorem invCgVel_apply (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : invCgVel φ σ τ = φ σ τ := by rfl

/-- Algebraic reciprocity from physical coordinates to hodograph coordinates and back: if
$(\varphi, \psi)$ takes the forward CGT values at $(\sigma, \tau) = \mathrm{cgCoord}(x, t)$, then
`invCgCoord`, `invCgEta`, and `invCgVel` recover $(x, t)$, $\eta(x, t)$, and $u(x, t)$. -/
theorem invCgCoord_comp_cgCoord {η u φ ψ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ : φ (cgCoord η u (x, t)).1 (cgCoord η u (x, t)).2 = cgPhiVal u x t)
    (hψ : ψ (cgCoord η u (x, t)).1 (cgCoord η u (x, t)).2 = cgPsiVal η u x t) :
    invCgCoord φ ψ (cgCoord η u (x, t)) = (x, t) ∧
      invCgEta φ ψ (cgCoord η u (x, t)).1 (cgCoord η u (x, t)).2 = η x t ∧
      invCgVel φ (cgCoord η u (x, t)).1 (cgCoord η u (x, t)).2 = u x t := by
  refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
  · rw [invCgCoord_fst, hψ, hφ, cgCoord_fst, cgPsiVal_apply, cgPhiVal_apply]; ring
  · rw [invCgCoord_snd, hφ, cgCoord_snd, cgPhiVal_apply]; ring
  · rw [invCgEta_apply, hψ, hφ, cgPsiVal_apply, cgPhiVal_apply]; ring
  · rw [invCgVel_apply, hφ, cgPhiVal_apply]

/-- Algebraic reciprocity from hodograph coordinates to physical coordinates and back: if
$(\eta, u)$ takes the inverse CGT values at $(x, t) = \mathrm{invCgCoord}(\sigma, \tau)$, then
`cgCoord`, `cgPhiVal`, and `cgPsiVal` recover $(\sigma, \tau)$, $\varphi(\sigma, \tau)$, and
$\psi(\sigma, \tau)$. -/
theorem cgCoord_comp_invCgCoord {η u φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hu : u (invCgCoord φ ψ (σ, τ)).1 (invCgCoord φ ψ (σ, τ)).2 = invCgVel φ σ τ)
    (hη : η (invCgCoord φ ψ (σ, τ)).1 (invCgCoord φ ψ (σ, τ)).2 = invCgEta φ ψ σ τ) :
    cgCoord η u (invCgCoord φ ψ (σ, τ)) = (σ, τ) ∧
      cgPhiVal u (invCgCoord φ ψ (σ, τ)).1 (invCgCoord φ ψ (σ, τ)).2 = φ σ τ ∧
      cgPsiVal η u (invCgCoord φ ψ (σ, τ)).1 (invCgCoord φ ψ (σ, τ)).2 = ψ σ τ := by
  refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
  · rw [cgCoord_fst, hη, invCgCoord_fst, invCgEta_apply]; ring
  · rw [cgCoord_snd, hu, invCgCoord_snd, invCgVel_apply]; ring
  · rw [cgPhiVal_apply, hu, invCgVel_apply]
  · rw [cgPsiVal_apply, hη, hu, invCgEta_apply, invCgVel_apply]; ring

/-- Genuine Fréchet-derivative Jacobian determinant
$\det \frac{\partial(\sigma, \tau)}{\partial(x, t)}$ of `cgCoord η u` at $(x, t)$. -/
def cgJacobianDet (η u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ (cgCoord η u) (x, t) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)

theorem cgJacobianDet_def (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    cgJacobianDet η u x t =
      LinearMap.det (fderiv ℝ (cgCoord η u) (x, t) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by rfl

/-- Genuine Fréchet-derivative Jacobian determinant
$\det \frac{\partial(x, t)}{\partial(\sigma, \tau)}$ of `invCgCoord φ ψ` at $(\sigma, \tau)$. -/
def invCgJacobianDet (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ (invCgCoord φ ψ) (σ, τ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)

theorem invCgJacobianDet_def (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    invCgJacobianDet φ ψ σ τ =
      LinearMap.det (fderiv ℝ (invCgCoord φ ψ) (σ, τ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by rfl

private lemma hasFDerivAt_cgCoord {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    HasFDerivAt (cgCoord η u)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + fderiv ℝ (Function.uncurry η) (x, t)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ - fderiv ℝ (Function.uncurry u) (x, t)))
      (x, t) :=
  (hasFDerivAt_fst.add hη.hasFDerivAt).prodMk (hasFDerivAt_snd.sub hu.hasFDerivAt)

/-- Explicit partial-derivative formula for the forward CGT Jacobian determinant:
$\det \frac{\partial(\sigma, \tau)}{\partial(x, t)} = (1 + \eta_x)(1 - u_t) + \eta_t u_x$. -/
theorem cgJacobianDet_eq {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    cgJacobianDet η u x t =
      (1 + deriv (fun x' ↦ η x' t) x) * (1 - deriv (fun t' ↦ u x t') t) +
        deriv (fun t' ↦ η x t') t * deriv (fun x' ↦ u x' t) x := by
  rw [cgJacobianDet_def, (hasFDerivAt_cgCoord hη hu).fderiv, det_prod_linearMap]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    deriv_fst_eq_fderiv hη, deriv_snd_eq_fderiv hη,
    deriv_fst_eq_fderiv hu, deriv_snd_eq_fderiv hu]
  ring

/-- Explicit partial-derivative formula for the inverse CGT Jacobian determinant:
$\det \frac{\partial(x, t)}{\partial(\sigma, \tau)} =
(1 - \psi_\sigma)(1 + \varphi_\tau) + (\varphi + \psi_\tau)\varphi_\sigma$. -/
theorem invCgJacobianDet_eq {φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ)) :
    invCgJacobianDet φ ψ σ τ =
      (1 - deriv (fun σ' ↦ ψ σ' τ) σ) * (1 + deriv (fun τ' ↦ φ σ τ') τ) +
        (φ σ τ + deriv (fun τ' ↦ ψ σ τ') τ) * deriv (fun σ' ↦ φ σ' τ) σ := by
  have hprod : HasFDerivAt (invCgCoord φ ψ) _ (σ, τ) :=
    ((hasFDerivAt_fst.sub hψ.hasFDerivAt).add (hasFDerivAt_sq_half hφ)).prodMk
      (hasFDerivAt_snd.add hφ.hasFDerivAt)
  rw [invCgJacobianDet_def, hprod.fderiv, det_prod_linearMap]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    Function.uncurry_apply_pair, deriv_fst_eq_fderiv hφ, deriv_snd_eq_fderiv hφ,
    deriv_fst_eq_fderiv hψ, deriv_snd_eq_fderiv hψ]
  ring

/-- Classical solution predicate for the first-order linearized hodograph system
$\partial_\tau \psi + \sigma \partial_\sigma \varphi + \varphi = 0$ and
$\partial_\tau \varphi + \partial_\sigma \psi = 0$ on $U \subseteq \mathbb{R}^2$. -/
def SolvesHodographSystemOn (φ ψ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ q ∈ U, DifferentiableAt ℝ (Function.uncurry φ) q ∧
    DifferentiableAt ℝ (Function.uncurry ψ) q) ∧
  ∀ σ τ, (σ, τ) ∈ U →
    (deriv (fun τ' ↦ ψ σ τ') τ + σ * deriv (fun σ' ↦ φ σ' τ) σ + φ σ τ = 0) ∧
    (deriv (fun τ' ↦ φ σ τ') τ + deriv (fun σ' ↦ ψ σ' τ) σ = 0)

theorem solvesHodographSystemOn_def (φ ψ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    SolvesHodographSystemOn φ ψ U ↔
      (∀ q ∈ U, DifferentiableAt ℝ (Function.uncurry φ) q ∧
        DifferentiableAt ℝ (Function.uncurry ψ) q) ∧
      ∀ σ τ, (σ, τ) ∈ U →
        (deriv (fun τ' ↦ ψ σ τ') τ + σ * deriv (fun σ' ↦ φ σ' τ) σ + φ σ τ = 0) ∧
        (deriv (fun τ' ↦ φ σ τ') τ + deriv (fun σ' ↦ ψ σ' τ) σ = 0) := by rfl

/-- Classical $C^2$ solution predicate for the scalar second-order hodograph wave equation
$\partial_\tau^2 \psi = \sigma \partial_\sigma^2 \psi + \partial_\sigma \psi$ on
$U \subseteq \mathbb{R}^2$. -/
def SolvesHodographWaveEqOn (ψ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry ψ) U ∧
  ∀ q ∈ U,
    iteratedDeriv 2 (fun τ' ↦ ψ q.1 τ') q.2 =
      q.1 * iteratedDeriv 2 (fun σ' ↦ ψ σ' q.2) q.1 + deriv (fun σ' ↦ ψ σ' q.2) q.1

theorem solvesHodographWaveEqOn_def (ψ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    SolvesHodographWaveEqOn ψ U ↔
      ContDiffOn ℝ 2 (Function.uncurry ψ) U ∧
      ∀ q ∈ U,
        iteratedDeriv 2 (fun τ' ↦ ψ q.1 τ') q.2 =
          q.1 * iteratedDeriv 2 (fun σ' ↦ ψ σ' q.2) q.1 + deriv (fun σ' ↦ ψ σ' q.2) q.1 := by rfl

private lemma cg_chain_eval {η u G : ℝ → ℝ → ℝ} {x t σ τ : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t))
    (hG : DifferentiableAt ℝ (Function.uncurry G) (σ, τ))
    (heq : L = (fderiv ℝ (Function.uncurry G) (σ, τ)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + fderiv ℝ (Function.uncurry η) (x, t)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ - fderiv ℝ (Function.uncurry u) (x, t)))) :
    L (1, 0) = (1 + deriv (fun x' ↦ η x' t) x) * deriv (fun σ' ↦ G σ' τ) σ -
        deriv (fun x' ↦ u x' t) x * deriv (fun τ' ↦ G σ τ') τ ∧
      L (0, 1) = deriv (fun t' ↦ η x t') t * deriv (fun σ' ↦ G σ' τ) σ +
        (1 - deriv (fun t' ↦ u x t') t) * deriv (fun τ' ↦ G σ τ') τ := by
  subst heq
  constructor
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      fderiv_uncurry_apply hG, ← deriv_fst_eq_fderiv hη, ← deriv_fst_eq_fderiv hu]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      fderiv_uncurry_apply hG, ← deriv_snd_eq_fderiv hη, ← deriv_snd_eq_fderiv hu]
    ring

/-- Universal Carrier–Greenspan Jacobian identities: whenever $(\eta, u)$ is jointly differentiable
at $(x, t)$, $(\varphi, \psi)$ is jointly differentiable at $(\sigma, \tau) = \mathrm{cgCoord}(x,t)$
and the CGT relations hold near $(x, t)$, multiplying the hodograph residuals by
`cgJacobianDet η u x t` yields the dimensionless NSWE momentum and mass residuals at $(x, t)$. -/
theorem cgJacobian_hodograph_identities {η u φ ψ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (cgCoord η u (x, t)))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (cgCoord η u (x, t)))
    (hrelφ : ∀ᶠ p in 𝓝 (x, t), u p.1 p.2 = φ (p.1 + η p.1 p.2) (p.2 - u p.1 p.2))
    (hrelψ : ∀ᶠ p in 𝓝 (x, t),
      η p.1 p.2 + (u p.1 p.2) ^ 2 / 2 = ψ (p.1 + η p.1 p.2) (p.2 - u p.1 p.2)) :
    let σ := (cgCoord η u (x, t)).1
    let τ := (cgCoord η u (x, t)).2
    cgJacobianDet η u x t *
        (deriv (fun τ' ↦ φ σ τ') τ + deriv (fun σ' ↦ ψ σ' τ) σ) =
      deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
        deriv (fun x' ↦ η x' t) x ∧
    cgJacobianDet η u x t *
        (deriv (fun τ' ↦ ψ σ τ') τ + σ * deriv (fun σ' ↦ φ σ' τ) σ + φ σ τ) =
      deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
        (x + η x t) * deriv (fun x' ↦ u x' t) x := by
  intro σ τ
  have huφ : φ σ τ = u x t := hrelφ.self_of_nhds.symm
  have hσ_def : σ = x + η x t := cgCoord_fst η u (x, t)
  have hq : cgCoord η u (x, t) = (σ, τ) := Prod.ext rfl rfl
  have hcg := hasFDerivAt_cgCoord hη hu
  have hevφ : Function.uncurry u =ᶠ[𝓝 (x, t)] (Function.uncurry φ ∘ cgCoord η u) :=
    hrelφ.mono fun ⟨x', t'⟩ h ↦ by
      rw [Function.comp_apply, ← Prod.eta (cgCoord η u (x', t')), cgCoord_fst, cgCoord_snd]
      exact h
  have hfderivφ := hevφ.fderiv_eq.trans ((hq ▸ hφ.hasFDerivAt).comp (x, t) hcg).fderiv
  have hevψ : (fun p : ℝ × ℝ ↦ Function.uncurry η p + (Function.uncurry u p) ^ 2 / 2) =ᶠ[𝓝 (x, t)]
      (Function.uncurry ψ ∘ cgCoord η u) :=
    hrelψ.mono fun ⟨x', t'⟩ h ↦ by
      rw [Function.comp_apply, ← Prod.eta (cgCoord η u (x', t')), cgCoord_fst, cgCoord_snd]
      exact h
  have hfderivψ := (hη.hasFDerivAt.add (hasFDerivAt_sq_half hu)).fderiv.symm.trans
    (hevψ.fderiv_eq.trans ((hq ▸ hψ.hasFDerivAt).comp (x, t) hcg).fderiv)
  obtain ⟨hc1, hc2⟩ := cg_chain_eval hη hu (hq ▸ hφ) hfderivφ
  obtain ⟨hc3, hc4⟩ := cg_chain_eval hη hu (hq ▸ hψ) hfderivψ
  simp only [add_apply, smul_apply, smul_eq_mul, Function.uncurry_apply_pair,
    ← deriv_fst_eq_fderiv hη, ← deriv_snd_eq_fderiv hη,
    ← deriv_fst_eq_fderiv hu, ← deriv_snd_eq_fderiv hu] at hc1 hc2 hc3 hc4
  have htotx : deriv (fun x' ↦ x' + η x' t) x = 1 + deriv (fun x' ↦ η x' t) x := by
    simpa [deriv_fst_eq_fderiv hη] using
      ((hasDerivAt_id x).fun_add (hasDerivAt_fst_of_uncurry hη)).deriv
  rw [cgJacobianDet_eq hη hu, htotx, huφ]
  refine ⟨?_, ?_⟩
  · linear_combination deriv (fun t' ↦ η x t') t * hc1 -
      (1 + deriv (fun x' ↦ η x' t) x) * hc2 - (1 - deriv (fun t' ↦ u x t') t) * hc3 -
      deriv (fun x' ↦ u x' t) x * hc4
  · rw [← hσ_def]
    linear_combination deriv (fun t' ↦ η x t') t * hc3 -
      (1 + deriv (fun x' ↦ η x' t) x) * hc4 -
      σ * (1 - deriv (fun t' ↦ u x t') t) * hc1 -
      σ * deriv (fun x' ↦ u x' t) x * hc2

/-- Exact two-way PDE equivalence under the Carrier–Greenspan transformation on an open domain
$\Omega$ with non-vanishing forward CGT Jacobian determinant. -/
theorem solvesDimensionlessNSWEOn_iff_hodograph {η u φ ψ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω)
    (hηu : ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry η) p ∧
      DifferentiableAt ℝ (Function.uncurry u) p)
    (hφψ : ∀ q ∈ cgCoord η u '' Ω, DifferentiableAt ℝ (Function.uncurry φ) q ∧
      DifferentiableAt ℝ (Function.uncurry ψ) q)
    (hrelφ : ∀ p ∈ Ω, u p.1 p.2 = φ (p.1 + η p.1 p.2) (p.2 - u p.1 p.2))
    (hrelψ : ∀ p ∈ Ω,
      η p.1 p.2 + (u p.1 p.2) ^ 2 / 2 = ψ (p.1 + η p.1 p.2) (p.2 - u p.1 p.2))
    (hJ : ∀ p ∈ Ω, cgJacobianDet η u p.1 p.2 ≠ 0) :
    SolvesDimensionlessNSWEOn η u Ω ↔
      SolvesHodographSystemOn φ ψ (cgCoord η u '' Ω) := by
  have hPointwise : ∀ x t, (x, t) ∈ Ω →
      let σ := (cgCoord η u (x, t)).1
      let τ := (cgCoord η u (x, t)).2
      ((deriv (fun t' ↦ η x t') t + u x t * deriv (fun x' ↦ x' + η x' t) x +
          (x + η x t) * deriv (fun x' ↦ u x' t) x = 0) ∧
        (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
          deriv (fun x' ↦ η x' t) x = 0)) ↔
      ((deriv (fun τ' ↦ ψ σ τ') τ + σ * deriv (fun σ' ↦ φ σ' τ) σ + φ σ τ = 0) ∧
        (deriv (fun τ' ↦ φ σ τ') τ + deriv (fun σ' ↦ ψ σ' τ) σ = 0)) := by
    intro x t hp
    have hqmem : cgCoord η u (x, t) ∈ cgCoord η u '' Ω := ⟨(x, t), hp, rfl⟩
    obtain ⟨hid1, hid2⟩ := cgJacobian_hodograph_identities
      (hηu (x, t) hp).1 (hηu (x, t) hp).2 (hφψ _ hqmem).1 (hφψ _ hqmem).2
      (Filter.eventually_of_mem (hΩ.mem_nhds hp) hrelφ)
      (Filter.eventually_of_mem (hΩ.mem_nhds hp) hrelψ)
    have hJp : cgJacobianDet η u x t ≠ 0 := hJ (x, t) hp
    dsimp only
    rw [← hid2, ← hid1, mul_eq_zero_iff_left hJp, mul_eq_zero_iff_left hJp]
  constructor
  · rintro ⟨_, hNSWE⟩
    refine ⟨hφψ, fun σ τ ⟨⟨x, t⟩, hp, hqeq⟩ ↦ ?_⟩
    simpa only [congr_arg Prod.fst hqeq, congr_arg Prod.snd hqeq] using
      (hPointwise x t hp).mp (hNSWE x t hp)
  · rintro ⟨_, hHodo⟩
    exact ⟨hηu, fun x t hp ↦ (hPointwise x t hp).mpr (hHodo _ _ ⟨(x, t), hp, rfl⟩)⟩

/-- Eliminating $\varphi$ from a $C^2$ solution $(\varphi, \psi)$ of the first-order hodograph
system on an open domain $U \subseteq \mathbb{R}^2$ yields the second-order scalar hodograph wave
equation $\partial_\tau^2 \psi = \sigma \partial_\sigma^2 \psi + \partial_\sigma \psi$ on $U$. -/
theorem solvesHodographWaveEqOn_of_system {φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) U)
    (hψ : ContDiffOn ℝ 2 (Function.uncurry ψ) U)
    (hSys : SolvesHodographSystemOn φ ψ U) :
    SolvesHodographWaveEqOn ψ U := by
  refine ⟨hψ, fun ⟨σ, τ⟩ hq ↦ ?_⟩
  let F : ℝ × ℝ → ℝ := Function.uncurry φ
  have hU_nhds : U ∈ 𝓝 (σ, τ) := hU.mem_nhds hq
  have hφ_at : ContDiffAt ℝ 2 F (σ, τ) := hφ.contDiffAt hU_nhds
  have hsymm : IsSymmSndFDerivAt ℝ F (σ, τ) := hφ_at.isSymmSndFDerivAt (by simp)
  have hdfF : DifferentiableAt ℝ (fderiv ℝ F) (σ, τ) :=
    (hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let eval10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  let eval01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  have hτ_nhds : {τ' : ℝ | (σ, τ') ∈ U} ∈ 𝓝 τ :=
    ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds hU_nhds
  have hσ_nhds : {σ' : ℝ | (σ', τ) ∈ U} ∈ 𝓝 σ :=
    ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds hU_nhds
  have hev_ψτ : deriv (fun τ'' ↦ ψ σ τ'') =ᶠ[𝓝 τ]
      fun τ' ↦ -(σ * fderiv ℝ F (σ, τ') (1, 0)) - φ σ τ' := by
    filter_upwards [hτ_nhds] with τ' hτ'
    have h := (hSys.2 σ τ' hτ').1
    rw [deriv_fst_eq_fderiv (hSys.1 (σ, τ') hτ').1] at h; linarith
  have hd_F10_τ : HasDerivAt (fun τ' ↦ fderiv ℝ F (σ, τ') (1, 0))
      (fderiv ℝ (fderiv ℝ F) (σ, τ) (0, 1) (1, 0)) τ :=
    eval10.hasFDerivAt.comp_hasDerivAt τ
      (hdfF.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ σ).prodMk (hasDerivAt_id τ)))
  have hd_φτ : HasDerivAt (fun τ' ↦ φ σ τ') (deriv (fun τ' ↦ φ σ τ') τ) τ := by
    rw [deriv_snd_eq_fderiv (hSys.1 (σ, τ) hq).1]
    exact hasDerivAt_snd_of_uncurry (hSys.1 (σ, τ) hq).1
  have hψ_ττ : iteratedDeriv 2 (fun τ' ↦ ψ σ τ') τ =
      -(σ * (fderiv ℝ (fderiv ℝ F) (σ, τ) (0, 1) (1, 0))) - deriv (fun τ' ↦ φ σ τ') τ := by
    rw [iteratedDeriv_two_eq, hev_ψτ.deriv_eq]
    exact ((hd_F10_τ.const_mul σ).fun_neg.fun_sub hd_φτ).deriv
  have hev_ψσ : deriv (fun σ'' ↦ ψ σ'' τ) =ᶠ[𝓝 σ]
      fun σ' ↦ -(fderiv ℝ F (σ', τ) (0, 1)) := by
    filter_upwards [hσ_nhds] with σ' hσ'
    have h := (hSys.2 σ' τ hσ').2
    rw [deriv_snd_eq_fderiv (hSys.1 (σ', τ) hσ').1] at h; linarith
  have hd_F01_σ : HasDerivAt (fun σ' ↦ fderiv ℝ F (σ', τ) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (σ, τ) (1, 0) (0, 1)) σ :=
    eval01.hasFDerivAt.comp_hasDerivAt σ
      (hdfF.hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ τ)))
  have hψ_σσ : iteratedDeriv 2 (fun σ' ↦ ψ σ' τ) σ =
      -(fderiv ℝ (fderiv ℝ F) (σ, τ) (1, 0) (0, 1)) := by
    rw [iteratedDeriv_two_eq, hev_ψσ.deriv_eq]; exact hd_F01_σ.fun_neg.deriv
  have heq2_at := (hSys.2 σ τ hq).2
  dsimp only; rw [hψ_ττ, hψ_σσ, hsymm.eq (0, 1) (1, 0)]; linarith

/-- For any solution $(\varphi, \psi)$ of the first-order hodograph system on $U$, the inverse CGT
Jacobian determinant at $(\sigma, \tau) \in U$ equals
$(1 + \varphi_\tau)^2 - \sigma \varphi_\sigma^2$. -/
theorem invCgJacobianDet_eq_of_hodographSystem {φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {σ τ : ℝ}
    (hSys : SolvesHodographSystemOn φ ψ U) (hq : (σ, τ) ∈ U) :
    invCgJacobianDet φ ψ σ τ =
      (1 + deriv (fun τ' ↦ φ σ τ') τ) ^ 2 - σ * (deriv (fun σ' ↦ φ σ' τ) σ) ^ 2 := by
  obtain ⟨hdiffφ, hdiffψ⟩ := hSys.1 (σ, τ) hq
  obtain ⟨heq1, heq2⟩ := hSys.2 σ τ hq
  rw [invCgJacobianDet_eq hdiffφ hdiffψ,
    show 1 - deriv (fun σ' ↦ ψ σ' τ) σ = 1 + deriv (fun τ' ↦ φ σ τ') τ by linarith,
    show φ σ τ + deriv (fun τ' ↦ ψ σ τ') τ = -σ * deriv (fun σ' ↦ φ σ' τ) σ by linarith]
  ring

/-- Wave-breaking / local diffeomorphism criterion for the forward Carrier–Greenspan coordinate
map: for $C^1$ fields $(\eta, u)$ at $p \in \mathbb{R}^2$, `cgJacobianDet η u p.1 p.2 ≠ 0` holds
if and only if `cgCoord η u` restricts to an open partial homeomorphism around $p$ with
differentiable inverse at `cgCoord η u p`. -/
theorem cgCoord_localDiffeo_iff_jacobian_ne_zero {η u : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hη : ContDiffAt ℝ 1 (Function.uncurry η) p)
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) p) :
    cgJacobianDet η u p.1 p.2 ≠ 0 ↔
      ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
        p ∈ e.source ∧ EqOn e (cgCoord η u) e.source ∧
          DifferentiableAt ℝ e.symm (cgCoord η u p) :=
  localDiffeo_iff_det_fderiv_ne_zero ((contDiffAt_fst.add hη).prodMk (contDiffAt_snd.sub hu))

/-- Wave-breaking / local diffeomorphism criterion for the inverse Carrier–Greenspan coordinate
map: for $C^1$ fields $(\varphi, \psi)$ at $q \in \mathbb{R}^2$, `invCgJacobianDet φ ψ q.1 q.2 ≠ 0`
holds if and only if `invCgCoord φ ψ` restricts to an open partial homeomorphism around $q$ with
differentiable inverse at `invCgCoord φ ψ q`. -/
theorem invCgCoord_localDiffeo_iff_jacobian_ne_zero {φ ψ : ℝ → ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) q)
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) q) :
    invCgJacobianDet φ ψ q.1 q.2 ≠ 0 ↔
      ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
        q ∈ e.source ∧ EqOn e (invCgCoord φ ψ) e.source ∧
          DifferentiableAt ℝ e.symm (invCgCoord φ ψ q) :=
  localDiffeo_iff_det_fderiv_ne_zero
    (((contDiffAt_fst.sub hψ).add ((hφ.pow 2).div_const 2)).prodMk (contDiffAt_snd.add hφ))

/-- Zero physical initial conditions $\eta(x, 0) = 0$ and $u(x, 0) = 0$ fix $(x, 0)$ under
`cgCoord` and yield zero initial hodograph values `cgPhiVal` and `cgPsiVal`. -/
theorem cgCoord_zero_initial {η u : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hη0 : ∀ x ∈ s, η x 0 = 0) (hu0 : ∀ x ∈ s, u x 0 = 0) {x : ℝ} (hx : x ∈ s) :
    cgCoord η u (x, 0) = (x, 0) ∧ cgPhiVal u x 0 = 0 ∧ cgPsiVal η u x 0 = 0 :=
  ⟨Prod.ext (by simp [hη0 x hx]) (by simp [hu0 x hx]), by simp [hu0 x hx],
    by simp [hη0 x hx, hu0 x hx]⟩

/-- Transformation of zero initial conditions to the hodograph initial-boundary value problem:
$\psi(\sigma, 0) = 0$, $\varphi(\sigma, 0) = 0$, and $\partial_\tau \psi(\sigma, 0) = 0$. -/
theorem hodograph_zero_initial {η u φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {σ : ℝ}
    (hη0 : η σ 0 = 0) (hu0 : u σ 0 = 0)
    (hφ_val : φ (cgCoord η u (σ, 0)).1 (cgCoord η u (σ, 0)).2 = cgPhiVal u σ 0)
    (hψ_val : ψ (cgCoord η u (σ, 0)).1 (cgCoord η u (σ, 0)).2 = cgPsiVal η u σ 0)
    (hSys : SolvesHodographSystemOn φ ψ U) (hU : (σ, 0) ∈ U)
    (hdφ0 : deriv (fun σ' ↦ φ σ' 0) σ = 0) :
    ψ σ 0 = 0 ∧ φ σ 0 = 0 ∧ deriv (fun τ' ↦ ψ σ τ') 0 = 0 := by
  have hφ0 : φ σ 0 = 0 := by simpa [hη0, hu0] using hφ_val
  have hψ0 : ψ σ 0 = 0 := by simpa [hη0, hu0] using hψ_val
  have heq1 := (hSys.2 σ 0 hU).1
  rw [hdφ0, hφ0] at heq1
  exact ⟨hψ0, hφ0, by linarith⟩

/-- Neighborhood version of `hodograph_zero_initial` when zero initial data hold near $\sigma$. -/
theorem hodograph_zero_initial_nhds {η u φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {σ : ℝ}
    (h0 : ∀ᶠ σ' in 𝓝 σ, η σ' 0 = 0 ∧ u σ' 0 = 0 ∧
      φ (cgCoord η u (σ', 0)).1 (cgCoord η u (σ', 0)).2 = cgPhiVal u σ' 0 ∧
      ψ (cgCoord η u (σ', 0)).1 (cgCoord η u (σ', 0)).2 = cgPsiVal η u σ' 0)
    (hSys : SolvesHodographSystemOn φ ψ U) (hU : (σ, 0) ∈ U) :
    ψ σ 0 = 0 ∧ φ σ 0 = 0 ∧ deriv (fun τ' ↦ ψ σ τ') 0 = 0 := by
  obtain ⟨hη0, hu0, hφ_val, hψ_val⟩ := h0.self_of_nhds
  have hevφ : (fun σ' ↦ φ σ' 0) =ᶠ[𝓝 σ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h0] with σ' ⟨hη', hu', hφ', _⟩; simpa [hη', hu'] using hφ'
  exact hodograph_zero_initial hη0 hu0 hφ_val hψ_val hSys hU
    (hevφ.deriv_eq.trans (deriv_const σ 0))

/-! ### 3. Bessel Radial Reduction, Shoreline Run-Up, Buoy Curve `Γ` & Manufactured Profiles -/

/-- Homogenized radial hodograph function
$\theta(\rho, \tau) = \psi(\sigma_L \rho^2, \tau) - \psi_{\mathrm{b}}(\tau)$ under
$\sigma = \sigma_L \rho^2$. -/
def besselRadialTheta (σ_L : ℝ) (ψ : ℝ → ℝ → ℝ) (ψ_b : ℝ → ℝ) (ρ τ : ℝ) : ℝ :=
  ψ (σ_L * ρ ^ 2) τ - ψ_b τ

theorem besselRadialTheta_def (σ_L : ℝ) (ψ : ℝ → ℝ → ℝ) (ψ_b : ℝ → ℝ) (ρ τ : ℝ) :
    besselRadialTheta σ_L ψ ψ_b ρ τ = ψ (σ_L * ρ ^ 2) τ - ψ_b τ := by rfl

/-- Boundary homogenization at $\rho = 1$: `besselRadialTheta σ_L ψ ψ_b 1 τ = 0` holds iff
$\psi(\sigma_L, \tau) = \psi_{\mathrm{b}}(\tau)$. -/
theorem besselRadialTheta_one_eq_zero_iff (σ_L : ℝ) (ψ : ℝ → ℝ → ℝ) (ψ_b : ℝ → ℝ) (τ : ℝ) :
    besselRadialTheta σ_L ψ ψ_b 1 τ = 0 ↔ ψ σ_L τ = ψ_b τ := by
  simp [besselRadialTheta_def, sub_eq_zero]

/-- Exact chain-rule equivalence between the hodograph wave equation at $(\sigma_L \rho^2, \tau)$
and the inhomogeneous cylindrical Bessel PDE
$\partial_\tau^2 \theta =
\frac{1}{4\sigma_L}(\partial_\rho^2 \theta + \frac{1}{\rho}\partial_\rho \theta)
- \psi_{\mathrm{b}}''(\tau)$ for $\sigma_L > 0$, $\rho > 0$, and $C^2$ data. -/
theorem solvesHodographWaveEq_iff_besselRadialPDE {σ_L ρ τ : ℝ} {ψ : ℝ → ℝ → ℝ} {ψ_b : ℝ → ℝ}
    (hσ_L : 0 < σ_L) (hρ : 0 < ρ)
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (σ_L * ρ ^ 2, τ))
    (hψ_b : ContDiffAt ℝ 2 ψ_b τ) :
    (iteratedDeriv 2 (fun τ' ↦ ψ (σ_L * ρ ^ 2) τ') τ =
      (σ_L * ρ ^ 2) * iteratedDeriv 2 (fun σ' ↦ ψ σ' τ) (σ_L * ρ ^ 2) +
        deriv (fun σ' ↦ ψ σ' τ) (σ_L * ρ ^ 2)) ↔
    (iteratedDeriv 2 (fun τ' ↦ besselRadialTheta σ_L ψ ψ_b ρ τ') τ =
      (1 / (4 * σ_L)) *
        (iteratedDeriv 2 (fun ρ' ↦ besselRadialTheta σ_L ψ ψ_b ρ' τ) ρ +
          (1 / ρ) * deriv (fun ρ' ↦ besselRadialTheta σ_L ψ ψ_b ρ' τ) ρ) -
        iteratedDeriv 2 ψ_b τ) := by
  set σ₀ := σ_L * ρ ^ 2
  let f : ℝ → ℝ := fun σ' ↦ ψ σ' τ
  let g : ℝ → ℝ := fun τ' ↦ ψ σ₀ τ'
  have hf : ContDiffAt ℝ 2 f σ₀ := hψ.comp σ₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hg : ContDiffAt ℝ 2 g τ := hψ.comp τ (contDiffAt_const.prodMk contDiffAt_id)
  have hθ_ττ : iteratedDeriv 2 (fun τ' ↦ besselRadialTheta σ_L ψ ψ_b ρ τ') τ =
      iteratedDeriv 2 g τ - iteratedDeriv 2 ψ_b τ := by
    have hsub := iteratedDerivWithin_sub (mem_univ τ) uniqueDiffOn_univ
      hg.contDiffWithinAt hψ_b.contDiffWithinAt
    rw [show (fun τ' ↦ besselRadialTheta σ_L ψ ψ_b ρ τ') = g - ψ_b from
      funext fun τ' ↦ by rw [besselRadialTheta_def]; rfl]
    simpa only [iteratedDerivWithin_univ] using hsub
  obtain ⟨V, hV_nhds, hV_diff⟩ : ∃ V ∈ 𝓝 σ₀, ContDiffOn ℝ 2 f V :=
    hf.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hV_nhds with ⟨W, hWV, hW_open, hσW⟩
  have hρ_nhds : {ρ' : ℝ | σ_L * ρ' ^ 2 ∈ W} ∈ 𝓝 ρ :=
    ((continuous_const.mul (continuous_pow 2)).continuousAt).preimage_mem_nhds
      (hW_open.mem_nhds hσW)
  have hquad : ∀ ρ' : ℝ, HasDerivAt (fun r : ℝ ↦ σ_L * r ^ 2) (2 * σ_L * ρ') ρ' := fun ρ' ↦ by
    convert ((hasDerivAt_id' ρ').fun_pow 2).const_mul σ_L using 1; ring
  have hdf_on_W : ∀ s ∈ W, DifferentiableAt ℝ f s := fun s hs ↦
    ((hV_diff s (hWV hs)).contDiffAt
      (Filter.mem_of_superset (hW_open.mem_nhds hs) hWV)).differentiableAt two_ne_zero
  have hdθ_ρ_ev : deriv (fun ρ' ↦ besselRadialTheta σ_L ψ ψ_b ρ' τ) =ᶠ[𝓝 ρ]
      fun ρ' ↦ (2 * σ_L * ρ') * deriv f (σ_L * ρ' ^ 2) := by
    filter_upwards [hρ_nhds] with ρ' hρ'
    have hd := (((hdf_on_W _ hρ').hasDerivAt.hasFDerivAt.comp_hasDerivAt ρ'
      (hquad ρ')).sub_const (ψ_b τ)).deriv
    dsimp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hd
    rw [show (fun r ↦ besselRadialTheta σ_L ψ ψ_b r τ) = fun r ↦ f (σ_L * r ^ 2) - ψ_b τ from
      funext fun r ↦ besselRadialTheta_def σ_L ψ ψ_b r τ, hd]
  have hdθ_ρ : deriv (fun ρ' ↦ besselRadialTheta σ_L ψ ψ_b ρ' τ) ρ =
      (2 * σ_L * ρ) * deriv f σ₀ := hdθ_ρ_ev.self_of_nhds
  have hdiff_df : DifferentiableAt ℝ (deriv f) σ₀ := by
    have hw := (hf.contDiffWithinAt (s := univ)).differentiableWithinAt_iteratedDerivWithin
      (m := 1) (by norm_num) (by rw [insert_eq_of_mem (mem_univ σ₀)]; exact uniqueDiffOn_univ)
    rwa [iteratedDerivWithin_univ, iteratedDeriv_one, differentiableWithinAt_univ] at hw
  have hd_df_comp : HasDerivAt (fun ρ' ↦ deriv f (σ_L * ρ' ^ 2))
      ((2 * σ_L * ρ) * iteratedDeriv 2 f σ₀) ρ := by
    have h1 := hdiff_df.hasDerivAt.hasFDerivAt.comp_hasDerivAt ρ (hquad ρ)
    dsimp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1
    rwa [← iteratedDeriv_two_eq] at h1
  have hd_lin : HasDerivAt (fun ρ' : ℝ ↦ 2 * σ_L * ρ') (2 * σ_L) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (2 * σ_L)
  have hdθ_ρρ : iteratedDeriv 2 (fun ρ' ↦ besselRadialTheta σ_L ψ ψ_b ρ' τ) ρ =
      4 * σ_L ^ 2 * ρ ^ 2 * iteratedDeriv 2 f σ₀ + 2 * σ_L * deriv f σ₀ := by
    rw [iteratedDeriv_two_eq, hdθ_ρ_ev.deriv_eq, (hd_lin.fun_mul hd_df_comp).deriv]; ring
  have hbessel_rhs :
      (1 / (4 * σ_L)) *
        (iteratedDeriv 2 (fun ρ' ↦ besselRadialTheta σ_L ψ ψ_b ρ' τ) ρ +
          (1 / ρ) * deriv (fun ρ' ↦ besselRadialTheta σ_L ψ ψ_b ρ' τ) ρ) =
      σ₀ * iteratedDeriv 2 f σ₀ + deriv f σ₀ := by
    rw [hdθ_ρρ, hdθ_ρ]; dsimp only [σ₀]; field_simp [hσ_L.ne', hρ.ne']; ring
  rw [hθ_ττ, hbessel_rhs]
  constructor <;> intro h <;> linarith

/-- Hodograph time $\tau = t + R'(t)$ at the moving shoreline from run-up record $R(t)$. -/
def shorelineTau (R : ℝ → ℝ) (t : ℝ) : ℝ := t + deriv R t

@[simp, grind =]
theorem shorelineTau_apply (R : ℝ → ℝ) (t : ℝ) : shorelineTau R t = t + deriv R t := by rfl

/-- Hodograph shoreline trace $\psi(0, \tau) = R(t) + \frac{1}{2} (R'(t))^2$ from $R(t)$. -/
def shorelinePsiFromRunup (R : ℝ → ℝ) (t : ℝ) : ℝ := R t + (deriv R t) ^ 2 / 2

@[simp, grind =]
theorem shorelinePsiFromRunup_apply (R : ℝ → ℝ) (t : ℝ) :
    shorelinePsiFromRunup R t = R t + (deriv R t) ^ 2 / 2 := by rfl

/-- Shoreline Carrier–Greenspan conversion derived from the physical NSWE system along a
differentiable zero-depth shoreline trajectory
$x_{\mathrm{sh}}(t') + \eta(x_{\mathrm{sh}}(t'), t') = 0$ with vertical run-up
$R(t') = \eta(x_{\mathrm{sh}}(t'), t')$ and $1 + \partial_x \eta \neq 0$. -/
theorem shoreline_cg_of_nswe {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {x_sh R : ℝ → ℝ} {t : ℝ}
    (hx_diff : DifferentiableAt ℝ x_sh t)
    (hx_sh : ∀ᶠ t' in 𝓝 t, x_sh t' + η (x_sh t') t' = 0)
    (hR : ∀ᶠ t' in 𝓝 t, R t' = η (x_sh t') t')
    (hNSWE : SolvesDimensionlessNSWEOn η u Ω)
    (hmem : (x_sh t, t) ∈ Ω)
    (hslope : 1 + deriv (fun x' ↦ η x' t) (x_sh t) ≠ 0) :
    u (x_sh t) t = -deriv R t ∧
      cgCoord η u (x_sh t, t) = (0, shorelineTau R t) ∧
      cgPsiVal η u (x_sh t) t = shorelinePsiFromRunup R t := by
  have hx0 : x_sh t + η (x_sh t) t = 0 := hx_sh.self_of_nhds
  have hRt : R t = η (x_sh t) t := hR.self_of_nhds
  obtain ⟨hη_diff, _⟩ := hNSWE.1 (x_sh t, t) hmem
  obtain ⟨hmass, _⟩ := hNSWE.2 (x_sh t) t hmem
  have htotx : deriv (fun x' ↦ x' + η x' t) (x_sh t) =
      1 + deriv (fun x' ↦ η x' t) (x_sh t) := by
    simpa [deriv_fst_eq_fderiv hη_diff] using
      ((hasDerivAt_id (x_sh t)).fun_add (hasDerivAt_fst_of_uncurry hη_diff)).deriv
  rw [hx0, zero_mul, add_zero, htotx] at hmass
  let γ : ℝ → ℝ × ℝ := fun t' ↦ (x_sh t', t')
  have hcurve : HasDerivAt γ (deriv x_sh t, 1) t :=
    hx_diff.hasDerivAt.prodMk (hasDerivAt_id t)
  have hcomp_η : HasDerivAt (fun t' ↦ η (x_sh t') t')
      (deriv x_sh t * deriv (fun x' ↦ η x' t) (x_sh t) +
        deriv (fun t' ↦ η (x_sh t) t') t) t := by
    have hFη : HasFDerivAt (Function.uncurry η)
        (fderiv ℝ (Function.uncurry η) (x_sh t, t)) (γ t) := hη_diff.hasFDerivAt
    simpa only [γ, Function.comp_def, Function.uncurry_apply_pair,
      fderiv_uncurry_apply hη_diff, one_mul] using hFη.comp_hasDerivAt t hcurve
  have hev0 : (fun t' ↦ x_sh t' + η (x_sh t') t') =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := hx_sh
  have hzero_deriv : deriv (fun t' ↦ x_sh t' + η (x_sh t') t') t = 0 :=
    hev0.deriv_eq.trans (deriv_const t 0)
  have hsum_deriv : deriv (fun t' ↦ x_sh t' + η (x_sh t') t') t =
      (1 + deriv (fun x' ↦ η x' t) (x_sh t)) * deriv x_sh t +
        deriv (fun t' ↦ η (x_sh t) t') t := by
    rw [(hx_diff.hasDerivAt.fun_add hcomp_η).deriv]; ring
  have hkin : (1 + deriv (fun x' ↦ η x' t) (x_sh t)) * (deriv x_sh t - u (x_sh t) t) = 0 := by
    linarith
  have hx_eq_u : deriv x_sh t = u (x_sh t) t :=
    sub_eq_zero.mp ((mul_eq_zero.mp hkin).resolve_left hslope)
  have hR_neg_x : R =ᶠ[𝓝 t] fun t' ↦ -x_sh t' := by
    filter_upwards [hx_sh, hR] with t' h1 h2; linarith
  have hdR : deriv R t = -deriv x_sh t :=
    hR_neg_x.deriv_eq.trans hx_diff.hasDerivAt.fun_neg.deriv
  have hu_eq : u (x_sh t) t = -deriv R t := by linarith
  refine ⟨hu_eq, Prod.ext (by simp [hx0]) ?_, ?_⟩
  · simp only [cgCoord_snd, shorelineTau_apply, hu_eq]; ring
  · simp only [cgPsiVal_apply, shorelinePsiFromRunup_apply, hRt, hu_eq]; ring

/-- Shoreline Carrier–Greenspan conversion derived from the hodograph system at $\sigma = 0$
under shoreline non-breaking $1 + \partial_\tau \varphi(0, \tau) \neq 0$. -/
theorem shoreline_cg_of_hodograph {φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {R : ℝ → ℝ} {τ : ℝ}
    (hSys : SolvesHodographSystemOn φ ψ U)
    (hmem : (0, τ) ∈ U)
    (hnonbreak : 1 + deriv (fun τ' ↦ φ 0 τ') τ ≠ 0)
    (hR_diff : DifferentiableAt ℝ R (τ + φ 0 τ))
    (hR_trace : ∀ᶠ τ' in 𝓝 τ, R (τ' + φ 0 τ') = invCgEta φ ψ 0 τ') :
    let t := τ + φ 0 τ
    deriv R t = -φ 0 τ ∧
      shorelineTau R t = τ ∧
      shorelinePsiFromRunup R t = ψ 0 τ := by
  intro t
  obtain ⟨hφ_diff, hψ_diff⟩ := hSys.1 (0, τ) hmem
  obtain ⟨heq1, _⟩ := hSys.2 0 τ hmem
  have hdψτ : deriv (fun τ' ↦ ψ 0 τ') τ = -φ 0 τ := by linarith
  have hdφτ : HasDerivAt (fun τ' ↦ φ 0 τ') (deriv (fun τ' ↦ φ 0 τ') τ) τ :=
    (hasDerivAt_snd_of_uncurry hφ_diff).differentiableAt.hasDerivAt
  have hd_time : HasDerivAt (fun τ' ↦ τ' + φ 0 τ') (1 + deriv (fun τ' ↦ φ 0 τ') τ) τ :=
    (hasDerivAt_id τ).fun_add hdφτ
  have hd_lhs : deriv (fun τ' ↦ R (τ' + φ 0 τ')) τ =
      deriv R t * (1 + deriv (fun τ' ↦ φ 0 τ') τ) := by
    have hd := (hR_diff.hasDerivAt.hasFDerivAt.comp_hasDerivAt τ hd_time).deriv
    dsimp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hd
    rw [hd]; dsimp only [t]; ring
  have hd_rhs : deriv (fun τ' ↦ invCgEta φ ψ 0 τ') τ =
      deriv (fun τ' ↦ ψ 0 τ') τ - φ 0 τ * deriv (fun τ' ↦ φ 0 τ') τ := by
    have hψ_at : HasDerivAt (fun τ' ↦ ψ 0 τ') (deriv (fun τ' ↦ ψ 0 τ') τ) τ :=
      (hasDerivAt_snd_of_uncurry hψ_diff).differentiableAt.hasDerivAt
    have hsq_at : HasDerivAt (fun τ' ↦ (φ 0 τ') ^ 2 / 2)
        (φ 0 τ * deriv (fun τ' ↦ φ 0 τ') τ) τ := by
      convert (hdφτ.fun_pow 2).div_const 2 using 1; ring
    rw [show (fun τ' ↦ invCgEta φ ψ 0 τ') = fun τ' ↦ ψ 0 τ' - (φ 0 τ') ^ 2 / 2 from
      funext fun τ' ↦ invCgEta_apply φ ψ 0 τ', (hψ_at.fun_sub hsq_at).deriv]
  have hev_trace : (fun τ' ↦ R (τ' + φ 0 τ')) =ᶠ[𝓝 τ] fun τ' ↦ invCgEta φ ψ 0 τ' := hR_trace
  have heq_deriv : deriv R t * (1 + deriv (fun τ' ↦ φ 0 τ') τ) =
      (-φ 0 τ) * (1 + deriv (fun τ' ↦ φ 0 τ') τ) := by
    have h := hev_trace.deriv_eq; rw [hd_lhs, hd_rhs, hdψτ] at h; linarith
  have hdR : deriv R t = -φ 0 τ := mul_right_cancel₀ hnonbreak heq_deriv
  have hRt : R t = ψ 0 τ - (φ 0 τ) ^ 2 / 2 := by
    simpa only [t, invCgEta_apply] using hR_trace.self_of_nhds
  refine ⟨hdR, ?_, ?_⟩
  · simp only [shorelineTau_apply, t, hdR]; ring
  · simp only [shorelinePsiFromRunup_apply, hRt, hdR]; ring

/-- Predicate characterizing a point $(\sigma_\Gamma, \tau)$ on the virtual buoy curve $\Gamma$
corresponding to physical buoy location $x = L$:
$\sigma_\Gamma = L + \psi(\sigma_\Gamma, \tau) - \frac{1}{2} \varphi(\sigma_\Gamma, \tau)^2$. -/
def IsBuoyCurveAt (L : ℝ) (φ ψ : ℝ → ℝ → ℝ) (σ_Γ : ℝ) (τ : ℝ) : Prop :=
  σ_Γ = L + ψ σ_Γ τ - (φ σ_Γ τ) ^ 2 / 2

theorem isBuoyCurveAt_def (L : ℝ) (φ ψ : ℝ → ℝ → ℝ) (σ_Γ τ : ℝ) :
    IsBuoyCurveAt L φ ψ σ_Γ τ ↔ σ_Γ = L + ψ σ_Γ τ - (φ σ_Γ τ) ^ 2 / 2 := by rfl

/-- `IsBuoyCurveAt` holds iff the absolute buoy residual vanishes. -/
theorem isBuoyCurveAt_iff_residual_eq_zero (L : ℝ) (φ ψ : ℝ → ℝ → ℝ) (σ_Γ τ : ℝ) :
    IsBuoyCurveAt L φ ψ σ_Γ τ ↔
      |σ_Γ - L - ψ σ_Γ τ + (φ σ_Γ τ) ^ 2 / 2| = 0 := by
  rw [isBuoyCurveAt_def, abs_eq_zero]; constructor <;> intro h <;> linarith

/-- Any root $\sigma_\Gamma$ of `IsBuoyCurveAt L φ ψ σ_Γ τ` globally minimizes the nonnegative
residual $\sigma \mapsto |\sigma - L - \psi(\sigma, \tau) + \varphi(\sigma, \tau)^2 / 2|$. -/
theorem buoyCurve_minimizes_residual {L : ℝ} {φ ψ : ℝ → ℝ → ℝ} {σ_Γ τ : ℝ}
    (hΓ : IsBuoyCurveAt L φ ψ σ_Γ τ) :
    IsMinOn (fun σ ↦ |σ - L - ψ σ τ + (φ σ τ) ^ 2 / 2|) univ σ_Γ := fun σ _ ↦ by
  dsimp only
  rw [(isBuoyCurveAt_iff_residual_eq_zero L φ ψ σ_Γ τ).mp hΓ]
  exact abs_nonneg _

/-- Banach fixed-point existence and uniqueness of $\sigma_\Gamma(\tau)$ whenever
$\sigma \mapsto \psi(\sigma, \tau) - \varphi(\sigma, \tau)^2 / 2$ is $K$-Lipschitz with $K < 1$. -/
theorem existsUnique_buoyCurve_of_contraction {L τ : ℝ} {φ ψ : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hK : K < 1)
    (hLip : LipschitzWith K (fun σ ↦ ψ σ τ - (φ σ τ) ^ 2 / 2)) :
    ∃! σ_Γ : ℝ, IsBuoyCurveAt L φ ψ σ_Γ τ := by
  let g : ℝ → ℝ := fun σ ↦ L + (ψ σ τ - (φ σ τ) ^ 2 / 2)
  have hg_lip : LipschitzWith K g := fun x y ↦ by simpa only [g, edist_add_left] using hLip x y
  have hcontr : ContractingWith K g := ⟨hK, hg_lip⟩
  refine ⟨hcontr.fixedPoint g, ?_, fun σ' hσ' ↦ ?_⟩
  · have hfp : g (hcontr.fixedPoint g) = hcontr.fixedPoint g := hcontr.fixedPoint_isFixedPt
    dsimp only; rw [isBuoyCurveAt_def]; dsimp only [g] at hfp; linarith
  · apply hcontr.fixedPoint_unique
    dsimp only at hσ'; rw [isBuoyCurveAt_def] at hσ'
    change g σ' = σ'; dsimp only [g]; linarith

/-- Physical wave-field recovery at the virtual buoy $x = L$ from hodograph data on $\Gamma$. -/
theorem buoyTrace_from_hodograph {L σ_Γ τ : ℝ} {φ ψ : ℝ → ℝ → ℝ}
    (hΓ : IsBuoyCurveAt L φ ψ σ_Γ τ) :
    invCgCoord φ ψ (σ_Γ, τ) = (L, τ + φ σ_Γ τ) ∧
      invCgEta φ ψ σ_Γ τ = ψ σ_Γ τ - (φ σ_Γ τ) ^ 2 / 2 ∧
      invCgVel φ σ_Γ τ = φ σ_Γ τ := by
  rw [isBuoyCurveAt_def] at hΓ
  refine ⟨Prod.ext ?_ (invCgCoord_snd φ ψ (σ_Γ, τ)), invCgEta_apply φ ψ σ_Γ τ,
    invCgVel_apply φ σ_Γ τ⟩
  rw [invCgCoord_fst]; linarith

/-! ### Non-Vacuity Benchmark: Exact Non-Constant Parabolic Shoreline Solution -/

/-- Exact smooth non-constant solution benchmark $(\eta(x, t) = x + t^2,\ u(x, t) = -t)$ with
hodograph fields
$(\varphi(\sigma, \tau) = -\tau / 2,\ \psi(\sigma, \tau) = \sigma / 2 + \tau^2 / 4)$
witnessing joint consistency of NSWE, hodograph systems, non-vanishing CGT Jacobians, and buoy
curve contraction. -/
theorem parabolicRunup_exact_benchmark (L τ : ℝ) :
    let η : ℝ → ℝ → ℝ := fun x t ↦ x + t ^ 2
    let u : ℝ → ℝ → ℝ := fun _ t ↦ -t
    let φ : ℝ → ℝ → ℝ := fun _ τ' ↦ -τ' / 2
    let ψ : ℝ → ℝ → ℝ := fun σ' τ' ↦ σ' / 2 + τ' ^ 2 / 4
    SolvesDimensionlessNSWEOn η u univ ∧
      SolvesHodographSystemOn φ ψ univ ∧
      SolvesHodographWaveEqOn ψ univ ∧
      (∀ x t : ℝ, cgJacobianDet η u x t = 4) ∧
      (∀ σ' τ' : ℝ, invCgJacobianDet φ ψ σ' τ' = 1 / 4) ∧
      (∃! σ_Γ : ℝ, IsBuoyCurveAt L φ ψ σ_Γ τ) := by
  intro η u φ ψ
  have hDiffη : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry η) p := fun _ ↦
    differentiableAt_fst.add (differentiableAt_snd.fun_pow 2)
  have hDiffu : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry u) p := fun _ ↦
    differentiableAt_snd.neg
  have hC2φ : ContDiffOn ℝ 2 (Function.uncurry φ) univ :=
    (contDiff_snd.neg.div_const 2).contDiffOn
  have hC2ψ : ContDiffOn ℝ 2 (Function.uncurry ψ) univ :=
    ((contDiff_fst.div_const 2).add ((contDiff_snd.pow 2).div_const 4)).contDiffOn
  have hdφσ : ∀ σ' τ' : ℝ, deriv (fun s : ℝ ↦ φ s τ') σ' = 0 := fun σ' τ' ↦
    deriv_const σ' (-τ' / 2)
  have hdφτ : ∀ σ' τ' : ℝ, deriv (fun s : ℝ ↦ φ σ' s) τ' = -(1 / 2) := fun _ τ' ↦ by
    dsimp only [φ]; rw [((hasDerivAt_id' τ').fun_neg.div_const 2).deriv]; ring
  have hSys : SolvesHodographSystemOn φ ψ univ := by
    refine ⟨fun _ _ ↦ ⟨(hC2φ.contDiffAt univ_mem).differentiableAt two_ne_zero,
      (hC2ψ.contDiffAt univ_mem).differentiableAt two_ne_zero⟩, fun σ' τ' _ ↦ ?_⟩
    have hdψτ : deriv (fun s : ℝ ↦ ψ σ' s) τ' = τ' / 2 := by
      dsimp only [ψ]
      rw [((hasDerivAt_const τ' (σ' / 2)).fun_add
        (((hasDerivAt_id' τ').fun_pow 2).div_const 4)).deriv]; ring
    have hdψσ : deriv (fun s : ℝ ↦ ψ s τ') σ' = 1 / 2 := by
      dsimp only [ψ]
      rw [(((hasDerivAt_id' σ').div_const 2).fun_add (hasDerivAt_const σ' (τ' ^ 2 / 4))).deriv]
      ring
    rw [hdψτ, hdφσ σ' τ', hdφτ σ' τ', hdψσ]; dsimp only [φ]; constructor <;> ring
  have hWave : SolvesHodographWaveEqOn ψ univ :=
    solvesHodographWaveEqOn_of_system isOpen_univ hC2φ hC2ψ hSys
  have hJ : ∀ x t : ℝ, cgJacobianDet η u x t = 4 := fun x t ↦ by
    rw [cgJacobianDet_eq (hDiffη (x, t)) (hDiffu (x, t))]
    have hdηx : deriv (fun x' : ℝ ↦ η x' t) x = 1 := by
      dsimp only [η]; rw [((hasDerivAt_id' x).fun_add (hasDerivAt_const x (t ^ 2))).deriv]; ring
    have hdut : deriv (fun t' : ℝ ↦ u x t') t = -1 := by
      dsimp only [u]; exact (hasDerivAt_id' t).fun_neg.deriv
    have hdux : deriv (fun x' : ℝ ↦ u x' t) x = 0 := deriv_const x (-t)
    rw [hdηx, hdut, hdux]; ring
  have hInvJ : ∀ σ' τ' : ℝ, invCgJacobianDet φ ψ σ' τ' = 1 / 4 := fun σ' τ' ↦ by
    rw [invCgJacobianDet_eq_of_hodographSystem hSys (mem_univ (σ', τ')),
      hdφσ σ' τ', hdφτ σ' τ']; ring
  have hNSWE : SolvesDimensionlessNSWEOn η u univ :=
    (solvesDimensionlessNSWEOn_iff_hodograph isOpen_univ
      (fun p _ ↦ ⟨hDiffη p, hDiffu p⟩)
      (fun _ _ ↦ ⟨(hC2φ.contDiffAt univ_mem).differentiableAt two_ne_zero,
        (hC2ψ.contDiffAt univ_mem).differentiableAt two_ne_zero⟩)
      (fun ⟨x, t⟩ _ ↦ by dsimp [η, u, φ]; ring)
      (fun ⟨x, t⟩ _ ↦ by dsimp [η, u, ψ]; ring)
      (fun ⟨x, t⟩ _ ↦ by rw [hJ x t]; norm_num)).mpr
      ⟨fun _ _ ↦ ⟨(hC2φ.contDiffAt univ_mem).differentiableAt two_ne_zero,
        (hC2ψ.contDiffAt univ_mem).differentiableAt two_ne_zero⟩,
        fun σ' τ' _ ↦ hSys.2 σ' τ' (mem_univ _)⟩
  have hBuoy : ∃! σ_Γ : ℝ, IsBuoyCurveAt L φ ψ σ_Γ τ := by
    refine existsUnique_buoyCurve_of_contraction (K := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.dist_eq, φ, ψ]
    rw [show (s₁ / 2 + τ ^ 2 / 4 - (-τ / 2) ^ 2 / 2) -
      (s₂ / 2 + τ ^ 2 / 4 - (-τ / 2) ^ 2 / 2) = (1 / 2) * (s₁ - s₂) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ⟨hNSWE, hSys, hWave, hJ, hInvJ, hBuoy⟩

/-! ### 4. Manufactured Initial Displacement Profiles -/

private lemma hasDerivAt_exp_quad (c x₀ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (c * (y - x₀) ^ 2))
      (2 * c * (x - x₀) * Real.exp (c * (x - x₀) ^ 2)) x := by
  have hq : HasDerivAt (fun y : ℝ ↦ c * (y - x₀) ^ 2) (2 * c * (x - x₀)) x := by
    convert (((hasDerivAt_id' x).sub_const x₀).fun_pow 2).const_mul c using 1; ring
  convert hq.exp using 1; ring

private lemma hasDerivAt_inv_cosh_lin (a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.cosh (a * y - b))⁻¹)
      (a * (-Real.sinh (a * x - b) / Real.cosh (a * x - b) ^ 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y - b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).sub_const b
  convert hlin.cosh.fun_inv (Real.cosh_pos _).ne' using 1; ring

private lemma abs_sinh_div_cosh_sq_le_one (u : ℝ) :
    |-Real.sinh u / Real.cosh u ^ 2| ≤ 1 := by
  have h1 : |Real.sinh u| ≤ Real.cosh u :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [Real.cosh_sq_sub_sinh_sq u])
      (Real.cosh_pos u).le)
  have hc : 1 ≤ Real.cosh u := Real.one_le_cosh u
  have hpos : 0 < Real.cosh u ^ 2 := sq_pos_of_pos (Real.cosh_pos u)
  rw [abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos]; nlinarith

private lemma abs_mul_exp_neg_sq_le_one (u : ℝ) : |u * Real.exp (-u ^ 2)| ≤ 1 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  have hexp : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  exact (by nlinarith [sq_abs u] : |u| ≤ 1 + u ^ 2).trans hexp

private lemma abs_two_mul_exp_neg_two_sq_le_one (u : ℝ) :
    |2 * u * Real.exp (-2 * u ^ 2)| ≤ 1 := by
  rw [show -2 * u ^ 2 = -(2 * u ^ 2) by ring, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (Real.exp_pos _),
    Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have hexp : 1 + 2 * u ^ 2 ≤ Real.exp (2 * u ^ 2) := by linarith [Real.add_one_le_exp (2 * u ^ 2)]
  exact (by nlinarith [sq_abs u] : 2 * |u| ≤ 1 + 2 * u ^ 2).trans hexp

/-- First manufactured initial wave profile (N-wave):
$\eta_0(x) = 0.005\, (\cosh(x - 16))^{-1} - 0.003\, \exp(-(x - 13)^2)$. -/
def initialNWave (x : ℝ) : ℝ :=
  (5 / 1000 : ℝ) * (Real.cosh (x - 16))⁻¹ - (3 / 1000 : ℝ) * Real.exp (-(x - 13) ^ 2)

theorem initialNWave_def (x : ℝ) :
    initialNWave x = (5 / 1000 : ℝ) * (Real.cosh (x - 16))⁻¹ -
      (3 / 1000 : ℝ) * Real.exp (-(x - 13) ^ 2) := by rfl

/-- `initialNWave` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_initialNWave : ContDiff ℝ ∞ initialNWave :=
  (contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const)).inv
    fun _ ↦ (Real.cosh_pos _).ne')).sub
    (contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg)))

/-- `initialNWave` is not identically zero. -/
theorem initialNWave_ne_zero : initialNWave ≠ 0 := fun h ↦ by
  have h16 : initialNWave 16 = 0 := congr_fun h 16
  rw [initialNWave_def, show Real.cosh ((16 : ℝ) - 16) = 1 by norm_num, inv_one,
    show (-(16 - 13 : ℝ) ^ 2) = -9 by norm_num] at h16
  linarith [Real.exp_le_one_iff.mpr (by norm_num : (-9 : ℝ) ≤ 0)]

/-- Strict initial non-breaking spatial Jacobian bound $0 < 1 + \eta_0'(x)$ for `initialNWave`. -/
theorem initialNWave_jacobian_pos (x : ℝ) : 0 < 1 + deriv initialNWave x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ (Real.cosh (y - 16))⁻¹)
      (-Real.sinh (x - 16) / Real.cosh (x - 16) ^ 2) x := by
    simpa using hasDerivAt_inv_cosh_lin 1 16 x
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y - 13) ^ 2))
      (-2 * (x - 13) * Real.exp (-(x - 13) ^ 2)) x := by
    simpa [neg_mul] using hasDerivAt_exp_quad (-1) 13 x
  have hd : deriv initialNWave x =
      (5 / 1000 : ℝ) * (-Real.sinh (x - 16) / Real.cosh (x - 16) ^ 2) +
        (6 / 1000 : ℝ) * ((x - 13) * Real.exp (-(x - 13) ^ 2)) := by
    unfold initialNWave
    rw [((hd1.const_mul (5 / 1000 : ℝ)).fun_sub (hd2.const_mul (3 / 1000 : ℝ))).deriv]; ring
  rw [hd]
  linarith [abs_sinh_div_cosh_sq_le_one (x - 16), abs_mul_exp_neg_sq_le_one (x - 13),
    neg_abs_le (-Real.sinh (x - 16) / Real.cosh (x - 16) ^ 2),
    neg_abs_le ((x - 13) * Real.exp (-(x - 13) ^ 2))]

/-- Second manufactured initial wave profile: $\eta_0(x) = 0.005\, ((\cosh(2x - 6))^{-1})^2$. -/
def initialSoliton (x : ℝ) : ℝ := (5 / 1000 : ℝ) * ((Real.cosh (2 * x - 6))⁻¹) ^ 2

theorem initialSoliton_def (x : ℝ) :
    initialSoliton x = (5 / 1000 : ℝ) * ((Real.cosh (2 * x - 6))⁻¹) ^ 2 := by rfl

/-- `initialSoliton` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_initialSoliton : ContDiff ℝ ∞ initialSoliton :=
  contDiff_const.mul (((Real.contDiff_cosh.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).inv
      fun _ ↦ (Real.cosh_pos _).ne').pow 2)

/-- `initialSoliton` is not identically zero. -/
theorem initialSoliton_ne_zero : initialSoliton ≠ 0 := fun h ↦ by
  have h3 : initialSoliton 3 = 0 := congr_fun h 3
  rw [initialSoliton_def, show Real.cosh (2 * (3 : ℝ) - 6) = 1 by norm_num] at h3; norm_num at h3

/-- Strict initial non-breaking spatial Jacobian bound $0 < 1 + \eta_0'(x)$ for `initialSoliton`. -/
theorem initialSoliton_jacobian_pos (x : ℝ) : 0 < 1 + deriv initialSoliton x := by
  have hd1 := hasDerivAt_inv_cosh_lin 2 6 x
  have hd : deriv initialSoliton x = (20 / 1000 : ℝ) * ((Real.cosh (2 * x - 6))⁻¹ *
      (-Real.sinh (2 * x - 6) / Real.cosh (2 * x - 6) ^ 2)) := by
    unfold initialSoliton; rw [((hd1.fun_pow 2).const_mul (5 / 1000 : ℝ)).deriv]; ring
  have hb1 := abs_sinh_div_cosh_sq_le_one (2 * x - 6)
  have hpos : 0 ≤ (Real.cosh (2 * x - 6))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
  have hle1 : (Real.cosh (2 * x - 6))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have hprod : |(Real.cosh (2 * x - 6))⁻¹ *
      (-Real.sinh (2 * x - 6) / Real.cosh (2 * x - 6) ^ 2)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hpos]
    nlinarith [abs_nonneg (-Real.sinh (2 * x - 6) / Real.cosh (2 * x - 6) ^ 2)]
  rw [hd]
  linarith [neg_abs_le ((Real.cosh (2 * x - 6))⁻¹ *
    (-Real.sinh (2 * x - 6) / Real.cosh (2 * x - 6) ^ 2))]

/-- Third manufactured initial wave profile: $\eta_0(x) = 0.005\, \exp(-(x - 7)^2)$. -/
def initialGauss (x : ℝ) : ℝ := (5 / 1000 : ℝ) * Real.exp (-(x - 7) ^ 2)

theorem initialGauss_def (x : ℝ) :
    initialGauss x = (5 / 1000 : ℝ) * Real.exp (-(x - 7) ^ 2) := by rfl

/-- `initialGauss` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_initialGauss : ContDiff ℝ ∞ initialGauss :=
  contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg))

/-- `initialGauss` is not identically zero. -/
theorem initialGauss_ne_zero : initialGauss ≠ 0 := fun h ↦ by
  have h7 : initialGauss 7 = 0 := congr_fun h 7; rw [initialGauss_def] at h7; simp at h7

/-- Strict initial non-breaking spatial Jacobian bound $0 < 1 + \eta_0'(x)$ for `initialGauss`. -/
theorem initialGauss_jacobian_pos (x : ℝ) : 0 < 1 + deriv initialGauss x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y - 7) ^ 2))
      (-2 * (x - 7) * Real.exp (-(x - 7) ^ 2)) x := by
    simpa [neg_mul] using hasDerivAt_exp_quad (-1) 7 x
  have hd : deriv initialGauss x =
      -(10 / 1000 : ℝ) * ((x - 7) * Real.exp (-(x - 7) ^ 2)) := by
    unfold initialGauss; rw [(hd1.const_mul (5 / 1000 : ℝ)).deriv]; ring
  rw [hd]
  linarith [abs_mul_exp_neg_sq_le_one (x - 7), le_abs_self ((x - 7) * Real.exp (-(x - 7) ^ 2))]

/-- Fourth manufactured initial profile:
$\eta_0(x) = 0.005\, \exp(-2(x - 6)^2) + 0.003\, \exp(-(x - 10)^2)$. -/
def initialTwoBumps (x : ℝ) : ℝ :=
  (5 / 1000 : ℝ) * Real.exp (-2 * (x - 6) ^ 2) + (3 / 1000 : ℝ) * Real.exp (-(x - 10) ^ 2)

theorem initialTwoBumps_def (x : ℝ) :
    initialTwoBumps x = (5 / 1000 : ℝ) * Real.exp (-2 * (x - 6) ^ 2) +
      (3 / 1000 : ℝ) * Real.exp (-(x - 10) ^ 2) := by rfl

/-- `initialTwoBumps` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_initialTwoBumps : ContDiff ℝ ∞ initialTwoBumps :=
  (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)))).add
    (contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg)))

/-- `initialTwoBumps` is not identically zero. -/
theorem initialTwoBumps_ne_zero : initialTwoBumps ≠ 0 := fun h ↦ by
  have h6 : initialTwoBumps 6 = 0 := congr_fun h 6
  rw [initialTwoBumps_def, show (-2 * ((6 : ℝ) - 6) ^ 2) = 0 by norm_num, Real.exp_zero,
    show (-(6 - 10 : ℝ) ^ 2) = -16 by norm_num] at h6
  linarith [Real.exp_pos (-16 : ℝ)]

/-- Strict initial non-breaking spatial Jacobian bound $0 < 1 + \eta_0'(x)$ for
`initialTwoBumps`. -/
theorem initialTwoBumps_jacobian_pos (x : ℝ) : 0 < 1 + deriv initialTwoBumps x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * (y - 6) ^ 2))
      (-4 * (x - 6) * Real.exp (-2 * (x - 6) ^ 2)) x := by
    convert hasDerivAt_exp_quad (-2) 6 x using 1; ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y - 10) ^ 2))
      (-2 * (x - 10) * Real.exp (-(x - 10) ^ 2)) x := by
    simpa [neg_mul] using hasDerivAt_exp_quad (-1) 10 x
  have hd : deriv initialTwoBumps x =
      -(10 / 1000 : ℝ) * (2 * (x - 6) * Real.exp (-2 * (x - 6) ^ 2)) -
        (6 / 1000 : ℝ) * ((x - 10) * Real.exp (-(x - 10) ^ 2)) := by
    unfold initialTwoBumps
    rw [((hd1.const_mul (5 / 1000 : ℝ)).fun_add (hd2.const_mul (3 / 1000 : ℝ))).deriv]; ring
  rw [hd]
  linarith [abs_two_mul_exp_neg_two_sq_le_one (x - 6), abs_mul_exp_neg_sq_le_one (x - 10),
    le_abs_self (2 * (x - 6) * Real.exp (-2 * (x - 6) ^ 2)),
    le_abs_self ((x - 10) * Real.exp (-(x - 10) ^ 2))]

end Papers.arxiv_2510_14177
