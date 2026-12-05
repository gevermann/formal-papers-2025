module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul A. Sanders, Robbin Bastiaansen, "Early
   warning of critical transitions: distinguishing tipping points from Turing destabilizations",
   arXiv:2510.01959, https://arxiv.org/abs/2510.01959. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TuringInstability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Linear Stability and Dispersion Theory for Two-Component Reaction-Diffusion Systems

This module formalizes under standard Lean axioms the analytical stability and dispersion-relation
theory for spatially homogeneous steady states of one-dimensional two-component reaction-diffusion
systems developed by Paul A. Sanders and Robbin Bastiaansen (`arXiv:2510.01959`, Section 2.1):

1. **One-dimensional reaction-diffusion PDE and homogeneous steady states**: `C^{1,2}` solution
   predicate `IsReactionDiffusion1DSol` bridged to `TauCeti.PDE.IsTwoSpeciesRDSol` on
   `EuclideanSpace ℝ (Fin 1)`, steady-state predicate `IsHomogeneousSteadyState`, and Fréchet
   Jacobian `reactionJacobian` bridged to `ODE.prodMatrixCLM`.
2. **Wavenumber dispersion matrix, complex Fourier eigenmodes, and perturbations**: diffusive
   Jacobian `dispersionMatrix2D`, linearized complex PDE `IsLinearizedRD1DSol` bridged to
   `TauCeti.PDE.IsLinearizedComplexRDSol`, Fourier plane-wave reduction
   `isLinearizedRD1DSol_exp_fourier_iff`, and nonlinear residual perturbation calculus
   `hasDerivAt_pdeResidual_perturbation` (cosine and zero-flux Neumann modes).
3. **Characteristic equation, dispersion branches, stability, and critical wavenumbers**:
   nontrivial eigenmode equivalence with the quadratic characteristic equation and
   `TauCeti.PDE.IsDispersionRoot`, principal growth rate `dominantGrowthRate2D`, Routh–Hurwitz
   characterization of `IsDispersionStable`, and homogeneous (`k_c = 0`) vs. heterogeneous Turing
   (`0 < k_c`) classification of `IsCriticalBifurcationWavenumber`.
4. **Dominant wavenumber existence and pre-bifurcation dichotomy**: coercive decay
   `tendsto_dominantGrowthRate2D_atTop_atBot`, existence `exists_isDominantWavenumber2D`, main
   dichotomy `dominant_wavenumber_eq_zero_or_sq_eq`, and pre-tipping / pre-Turing / critical
   witnesses.

## Main declarations

* `IsReactionDiffusion1DSol`, `IsHomogeneousSteadyState`, `reactionJacobian`,
  `hasFDerivAt_reactionPair`, `dispersionMatrix2D`, `IsLinearizedRD1DSol`,
  `isLinearizedRD1DSol_exp_fourier_iff`, `pdeResidual1D`, `hasDerivAt_pdeResidual_perturbation`.
* `exists_ne_zero_mulVec_dispersionMatrix2D_iff`, `charpoly_dispersionMatrix2D_eval_eq_zero_iff`,
  `dispersionEigenvaluePlus`, `dispersionEigenvalueMinus`, `dominantGrowthRate2D`,
  `IsDispersionStable`, `isDispersionStable_iff_routhHurwitz`, `IsCriticalBifurcationWavenumber`,
  `isCriticalBifurcationWavenumber_zero_stationary_iff`, `isCriticalBifurcationWavenumber_pos_iff`.
* `IsDominantWavenumber2D`, `tendsto_dominantGrowthRate2D_atTop_atBot`,
  `exists_isDominantWavenumber2D`, `dominant_wavenumber_eq_zero_or_sq_eq`,
  `dominant_wavenumber_eq_zero_of_le`, `exists_pos_dominantWavenumber_preTuringMatrix`.

## Source correspondence

- `main.tex`, Section 2.1:
  `\label{eq:theory_genequation}` (lines 141–153), `\label{eq:theory_lineareq}` (lines 153–181),
  `\label{eq:Theory_char_eq}` and critical wavenumbers (lines 182–187), and the dominant
  perturbation wavenumber dichotomy (line 188).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Laplacian Matrix Metric Polynomial Set
open scoped ContDiff Topology

namespace Papers.arxiv_2510_01959

/-! ### 1. One-Dimensional Two-Component Reaction-Diffusion PDE and Steady States -/

/-- Classical `C^{1,2}` solution predicate for the one-dimensional two-component reaction-diffusion
system `∂_t u = ∂_x^2 u + f(u, v)`, `∂_t v = δ ∂_x^2 v + g(u, v)` on time set `I` and `ℝ`. -/
def IsReactionDiffusion1DSol (f g : ℝ × ℝ → ℝ) (δ : ℝ) (I : Set ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
    ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧
    deriv (fun s ↦ u s x) t = deriv (deriv (u t)) x + f (u t x, v t x) ∧
    deriv (fun s ↦ v s x) t = δ * deriv (deriv (v t)) x + g (u t x, v t x)
theorem isReactionDiffusion1DSol_def (f g : ℝ × ℝ → ℝ) (δ : ℝ) (I : Set ℝ) (u v : ℝ → ℝ → ℝ) :
    IsReactionDiffusion1DSol f g δ I u v = (∀ t ∈ I, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧
      deriv (fun s ↦ u s x) t = deriv (deriv (u t)) x + f (u t x, v t x) ∧
      deriv (fun s ↦ v s x) t = δ * deriv (deriv (v t)) x + g (u t x, v t x)) := rfl
@[simp, grind =] theorem isReactionDiffusion1DSol_iff {f g : ℝ × ℝ → ℝ} {δ : ℝ} {I : Set ℝ}
    {u v : ℝ → ℝ → ℝ} :
    IsReactionDiffusion1DSol f g δ I u v ↔ ∀ t ∈ I, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧
      deriv (fun s ↦ u s x) t = deriv (deriv (u t)) x + f (u t x, v t x) ∧
      deriv (fun s ↦ v s x) t = δ * deriv (deriv (v t)) x + g (u t x, v t x) := Iff.rfl

/-- Restriction of `IsReactionDiffusion1DSol` to a subset `I ⊆ J`. -/
theorem IsReactionDiffusion1DSol.mono {f g : ℝ × ℝ → ℝ} {δ : ℝ} {I J : Set ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsReactionDiffusion1DSol f g δ J u v) (hIJ : I ⊆ J) :
    IsReactionDiffusion1DSol f g δ I u v := fun t ht x ↦ h t (hIJ ht) x

private lemma single_zero_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (x 0) = x := by ext i; fin_cases i; simp
private lemma single_zero_eval (s : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) s : EuclideanSpace ℝ (Fin 1)) 0 = s := by simp
private lemma contDiff_single_zero :
    ContDiff ℝ ⊤
      (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r : EuclideanSpace ℝ (Fin 1))) := by
  have heq : (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r : EuclideanSpace ℝ (Fin 1))) =
      fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext r; ext i; fin_cases i; simp
  rw [heq]; fun_prop
private lemma contDiff_proj_zero : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
private lemma contDiffAt_comp_proj_zero_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (x : EuclideanSpace ℝ (Fin 1)) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ h (y 0)) x ↔ ContDiffAt ℝ 2 h (x 0) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.comp x (contDiff_proj_zero.of_le le_top).contDiffAt⟩
  have hc' : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ h (y 0))
      (EuclideanSpace.single (0 : Fin 1) (x 0)) := (single_zero_apply_zero x).symm ▸ hc
  simpa only [Function.comp_def, single_zero_eval] using
    hc'.comp (x 0) (contDiff_single_zero.of_le (m := 2) le_top).contDiffAt

private lemma laplacian_fin_one_eq_deriv_deriv_normed {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin 1) → F} {x : EuclideanSpace ℝ (Fin 1)}
    (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = deriv (deriv (fun s : ℝ ↦ g (EuclideanSpace.single (0 : Fin 1) s))) (x 0) := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hx_eq := single_zero_apply_zero x
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf2, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, show b 0 = EuclideanSpace.single 0 1 by simp [b]]
  have hsmul : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
      fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext r; ext i; fin_cases i; simp
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r)
      (EuclideanSpace.single 0 1) s := fun s ↦ by
    rw [hsmul]; simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hderiv1 : deriv (fun s : ℝ ↦ g (EuclideanSpace.single (0 : Fin 1) s)) =ᶠ[𝓝 (x 0)]
      fun s : ℝ ↦ fderiv ℝ g (EuclideanSpace.single (0 : Fin 1) s) (EuclideanSpace.single 0 1) := by
    filter_upwards [(contDiff_single_zero.continuous.tendsto (x 0)).eventually (hx_eq.symm ▸ hgd)]
      with s hs
    exact (hs.hasFDerivAt.comp s (hline s).hasFDerivAt).hasDerivAt.deriv.trans (by simp)
  rw [hderiv1.deriv_eq]
  have hdiff_eval : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single 0 1))
      (EuclideanSpace.single (0 : Fin 1) (x 0)) := by
    rw [hx_eq]; exact hdf2.clm_apply (differentiableAt_const _)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, hx_eq] using
      (hdiff_eval.hasFDerivAt.comp (x 0) (hline (x 0)).hasFDerivAt).hasDerivAt.deriv.symm

/-- Scalar profiles `(u, v)` satisfy `IsReactionDiffusion1DSol f g δ I` if and only if their lifts
`(t, x) ↦ u t (x 0)`, `(t, x) ↦ v t (x 0)` satisfy `TauCeti.PDE.IsTwoSpeciesRDSol` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isReactionDiffusion1DSol_iff_isTwoSpeciesRDSol (f g : ℝ × ℝ → ℝ) (δ : ℝ) (I : Set ℝ)
    (u v : ℝ → ℝ → ℝ) :
    IsReactionDiffusion1DSol f g δ I u v ↔ TauCeti.PDE.IsTwoSpeciesRDSol f g δ I
      (fun t (x : EuclideanSpace ℝ (Fin 1)) ↦ u t (x 0))
      (fun t (x : EuclideanSpace ℝ (Fin 1)) ↦ v t (x 0)) := by
  rw [isReactionDiffusion1DSol_iff, TauCeti.PDE.isTwoSpeciesRDSol_iff]
  refine ⟨fun h t ht x ↦ ?_, fun h t ht r ↦ ?_⟩
  · obtain ⟨hu_t, hv_t, hu_x, hv_x, hdu, hdv⟩ := h t ht (x 0)
    have hu_lift := (contDiffAt_comp_proj_zero_iff (u t) x).mpr hu_x
    have hv_lift := (contDiffAt_comp_proj_zero_iff (v t) x).mpr hv_x
    refine ⟨hu_t, hv_t, hu_lift, hv_lift, ?_, ?_⟩
    · rw [TauCeti.PDE.laplacian_euclideanSpace_fin_one_eq_deriv_deriv hu_lift]
      simp only [single_zero_eval]; linarith
    · rw [TauCeti.PDE.laplacian_euclideanSpace_fin_one_eq_deriv_deriv hv_lift]
      simp only [single_zero_eval]; linarith
  · let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
    obtain ⟨hu_t, hv_t, hu_lift, hv_lift, hdu, hdv⟩ := h t ht x
    have hx0 : x 0 = r := single_zero_eval r
    rw [TauCeti.PDE.laplacian_euclideanSpace_fin_one_eq_deriv_deriv hu_lift] at hdu
    rw [TauCeti.PDE.laplacian_euclideanSpace_fin_one_eq_deriv_deriv hv_lift] at hdv
    have hu_x : ContDiffAt ℝ 2 (u t) r := hx0 ▸ (contDiffAt_comp_proj_zero_iff (u t) x).mp hu_lift
    have hv_x : ContDiffAt ℝ 2 (v t) r := hx0 ▸ (contDiffAt_comp_proj_zero_iff (v t) x).mp hv_lift
    simp only [single_zero_eval, hx0] at hu_t hv_t hdu hdv
    exact ⟨hu_t, hv_t, hu_x, hv_x, by linarith, by linarith⟩

/-- Profiles `(A, B)` on `EuclideanSpace ℝ (Fin 1)` solve `TauCeti.PDE.IsTwoSpeciesRDSol` if and
only if their coordinate slices `(t, r) ↦ A t (single 0 r)` solve `IsReactionDiffusion1DSol`. -/
theorem isTwoSpeciesRDSol_fin_one_iff_isReactionDiffusion1DSol (f g : ℝ × ℝ → ℝ) (δ : ℝ)
    (I : Set ℝ) (A B : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) :
    TauCeti.PDE.IsTwoSpeciesRDSol f g δ I A B ↔ IsReactionDiffusion1DSol f g δ I
      (fun t r ↦ A t (EuclideanSpace.single 0 r)) (fun t r ↦ B t (EuclideanSpace.single 0 r)) := by
  rw [isReactionDiffusion1DSol_iff_isTwoSpeciesRDSol]; simp only [single_zero_apply_zero]

/-- A pair `pt = (u_*, v_*) : ℝ × ℝ` is a **homogeneous steady state** of `(f, g)` if both local
reaction rates vanish at `pt`. -/
def IsHomogeneousSteadyState (f g : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) : Prop := f pt = 0 ∧ g pt = 0
theorem isHomogeneousSteadyState_def (f g : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    IsHomogeneousSteadyState f g pt = (f pt = 0 ∧ g pt = 0) := rfl
@[simp, grind =] theorem isHomogeneousSteadyState_iff {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ} :
    IsHomogeneousSteadyState f g pt ↔ f pt = 0 ∧ g pt = 0 := Iff.rfl

/-- Spatially uniform profiles `(t, _) ↦ u t`, `(t, _) ↦ v t` solve `IsReactionDiffusion1DSol` if
and only if `(u, v)` solves the planar reaction ODE `u' = f(u, v)`, `v' = g(u, v)` on `I`. -/
theorem isReactionDiffusion1DSol_const_space_iff {f g : ℝ × ℝ → ℝ} {δ : ℝ} {I : Set ℝ}
    {u v : ℝ → ℝ} :
    IsReactionDiffusion1DSol f g δ I (fun t _ ↦ u t) (fun t _ ↦ v t) ↔
      ∀ t ∈ I, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
        deriv u t = f (u t, v t) ∧ deriv v t = g (u t, v t) :=
  (isReactionDiffusion1DSol_iff_isTwoSpeciesRDSol f g δ I _ _).trans
    TauCeti.PDE.isTwoSpeciesRDSol_const_space_iff

/-- On a nonempty time set `I`, the constant profile `(t, x) ↦ (pt.1, pt.2)` solves
`IsReactionDiffusion1DSol f g δ I` if and only if `IsHomogeneousSteadyState f g pt`. -/
theorem isReactionDiffusion1DSol_const_iff {f g : ℝ × ℝ → ℝ} {δ : ℝ} {I : Set ℝ}
    (hI : I.Nonempty) (pt : ℝ × ℝ) :
    IsReactionDiffusion1DSol f g δ I (fun _ _ ↦ pt.1) (fun _ _ ↦ pt.2) ↔
      IsHomogeneousSteadyState f g pt := by
  rw [isReactionDiffusion1DSol_iff_isTwoSpeciesRDSol, TauCeti.PDE.isTwoSpeciesRDSol_const_iff hI,
    Prod.mk.eta, isHomogeneousSteadyState_iff]

/-- The `2 × 2` reaction Jacobian matrix of `(f, g)` at `pt : ℝ × ℝ`, with partial-derivative
entries `[[∂_u f(pt), ∂_v f(pt)], [∂_u g(pt), ∂_v g(pt)]]`. -/
noncomputable def reactionJacobian (f g : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![fderiv ℝ f pt (1, 0), fderiv ℝ f pt (0, 1)],
              ![fderiv ℝ g pt (1, 0), fderiv ℝ g pt (0, 1)]]
theorem reactionJacobian_def (f g : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    reactionJacobian f g pt = Matrix.of ![![fderiv ℝ f pt (1, 0), fderiv ℝ f pt (0, 1)],
      ![fderiv ℝ g pt (1, 0), fderiv ℝ g pt (0, 1)]] := rfl
@[simp, grind =] theorem reactionJacobian_apply_00 (f g : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    reactionJacobian f g pt 0 0 = fderiv ℝ f pt (1, 0) := rfl
@[simp, grind =] theorem reactionJacobian_apply_01 (f g : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    reactionJacobian f g pt 0 1 = fderiv ℝ f pt (0, 1) := rfl
@[simp, grind =] theorem reactionJacobian_apply_10 (f g : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    reactionJacobian f g pt 1 0 = fderiv ℝ g pt (1, 0) := rfl
@[simp, grind =] theorem reactionJacobian_apply_11 (f g : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    reactionJacobian f g pt 1 1 = fderiv ℝ g pt (0, 1) := rfl

private lemma fderiv_prod_10_eq_deriv {h : ℝ × ℝ → ℝ} {pt : ℝ × ℝ} (hh : DifferentiableAt ℝ h pt) :
    fderiv ℝ h pt (1, 0) = deriv (fun u ↦ h (u, pt.2)) pt.1 :=
  (((Prod.mk.eta (p := pt)).symm ▸ hh).hasFDerivAt.comp_hasDerivAt pt.1
    ((hasDerivAt_id pt.1).prodMk (hasDerivAt_const pt.1 pt.2))).deriv.symm

private lemma fderiv_prod_01_eq_deriv {h : ℝ × ℝ → ℝ} {pt : ℝ × ℝ} (hh : DifferentiableAt ℝ h pt) :
    fderiv ℝ h pt (0, 1) = deriv (fun v ↦ h (pt.1, v)) pt.2 :=
  (((Prod.mk.eta (p := pt)).symm ▸ hh).hasFDerivAt.comp_hasDerivAt pt.2
    ((hasDerivAt_const pt.2 pt.1).prodMk (hasDerivAt_id pt.2))).deriv.symm

/-- Guarded partial-derivative formula `∂_u f(pt) = deriv (u ↦ f(u, pt.2)) pt.1`. -/
theorem reactionJacobian_apply_00_eq_deriv {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f pt) :
    reactionJacobian f g pt 0 0 = deriv (fun u ↦ f (u, pt.2)) pt.1 := fderiv_prod_10_eq_deriv hf
/-- Guarded partial-derivative formula `∂_v f(pt) = deriv (v ↦ f(pt.1, v)) pt.2`. -/
theorem reactionJacobian_apply_01_eq_deriv {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f pt) :
    reactionJacobian f g pt 0 1 = deriv (fun v ↦ f (pt.1, v)) pt.2 := fderiv_prod_01_eq_deriv hf
/-- Guarded partial-derivative formula `∂_u g(pt) = deriv (u ↦ g(u, pt.2)) pt.1`. -/
theorem reactionJacobian_apply_10_eq_deriv {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g pt) :
    reactionJacobian f g pt 1 0 = deriv (fun u ↦ g (u, pt.2)) pt.1 := fderiv_prod_10_eq_deriv hg
/-- Guarded partial-derivative formula `∂_v g(pt) = deriv (v ↦ g(pt.1, v)) pt.2`. -/
theorem reactionJacobian_apply_11_eq_deriv {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g pt) :
    reactionJacobian f g pt 1 1 = deriv (fun v ↦ g (pt.1, v)) pt.2 := fderiv_prod_01_eq_deriv hg

/-- When `f` and `g` are differentiable at `pt`, the planar reaction map `p ↦ (f p, g p)` has
Fréchet derivative `ODE.prodMatrixCLM (reactionJacobian f g pt)` at `pt`. -/
theorem hasFDerivAt_reactionPair {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (f p, g p)) (ODE.prodMatrixCLM (reactionJacobian f g pt)) pt := by
  have hlin : ∀ L : ℝ × ℝ →L[ℝ] ℝ, ∀ p : ℝ × ℝ, L p = L (1, 0) * p.1 + L (0, 1) * p.2 :=
    fun L p ↦ by
      have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hp]
      rw [L.map_add, L.map_smul, L.map_smul]; simp [mul_comm]
  have hclm : (fderiv ℝ f pt).prod (fderiv ℝ g pt) = ODE.prodMatrixCLM (reactionJacobian f g pt) :=
    ContinuousLinearMap.ext fun p ↦ Prod.ext (hlin (fderiv ℝ f pt) p) (hlin (fderiv ℝ g pt) p)
  rw [← hclm]; exact hf.hasFDerivAt.prodMk hg.hasFDerivAt

/-! ### 2. Dispersion Matrix, Complex Exponential Eigenmodes, and Perturbation Calculus -/

/-- Wavenumber-dependent `2 × 2` dispersion matrix `M - k ^ 2 • diag(1, δ)`. -/
def dispersionMatrix2D (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M - k ^ 2 • Matrix.diagonal ![1, δ]
theorem dispersionMatrix2D_def (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionMatrix2D M δ k = M - k ^ 2 • Matrix.diagonal ![1, δ] := rfl
@[simp, grind =] theorem dispersionMatrix2D_apply_00 (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionMatrix2D M δ k 0 0 = M 0 0 - k ^ 2 := by simp [dispersionMatrix2D_def]
@[simp, grind =] theorem dispersionMatrix2D_apply_01 (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionMatrix2D M δ k 0 1 = M 0 1 := by simp [dispersionMatrix2D_def]
@[simp, grind =] theorem dispersionMatrix2D_apply_10 (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionMatrix2D M δ k 1 0 = M 1 0 := by simp [dispersionMatrix2D_def]
@[simp, grind =] theorem dispersionMatrix2D_apply_11 (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionMatrix2D M δ k 1 1 = M 1 1 - δ * k ^ 2 := by simp [dispersionMatrix2D_def, mul_comm]
@[simp, grind =] theorem dispersionMatrix2D_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) :
    dispersionMatrix2D M δ 0 = M := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem dispersionMatrix2D_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionMatrix2D M δ (-k) = dispersionMatrix2D M δ k := by simp [dispersionMatrix2D_def]
@[simp, grind =] theorem trace_dispersionMatrix2D (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionMatrix2D M δ k).trace = M.trace - (1 + δ) * k ^ 2 := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, dispersionMatrix2D_apply_00,
    dispersionMatrix2D_apply_11]; ring
@[simp, grind =] theorem det_dispersionMatrix2D (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionMatrix2D M δ k).det =
      (M 0 0 - k ^ 2) * (M 1 1 - δ * k ^ 2) - M 0 1 * M 1 0 := by
  rw [Matrix.det_fin_two, dispersionMatrix2D_apply_00, dispersionMatrix2D_apply_01,
    dispersionMatrix2D_apply_10, dispersionMatrix2D_apply_11]

/-- Trace of `dispersionMatrix2D M δ k` equals `TauCeti.PDE.dispersionAlpha M δ (k ^ 2)`. -/
theorem trace_dispersionMatrix2D_eq_dispersionAlpha (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionMatrix2D M δ k).trace = TauCeti.PDE.dispersionAlpha M δ (k ^ 2) := by
  rw [trace_dispersionMatrix2D, TauCeti.PDE.dispersionAlpha_def]; ring

/-- Determinant of `dispersionMatrix2D M δ k` equals `TauCeti.PDE.dispersionBeta M δ (k ^ 2)`. -/
theorem det_dispersionMatrix2D_eq_dispersionBeta (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionMatrix2D M δ k).det = TauCeti.PDE.dispersionBeta M δ (k ^ 2) := by
  rw [det_dispersionMatrix2D, TauCeti.PDE.dispersionBeta_def, Matrix.det_fin_two]; ring

/-- Classical `C^{1,2}` solution predicate for the 1D linearized complex reaction-diffusion PDE. -/
def IsLinearizedRD1DSol (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) (I : Set ℝ)
    (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    DifferentiableAt ℝ (fun s ↦ Ψ₁ s x) t ∧ DifferentiableAt ℝ (fun s ↦ Ψ₂ s x) t ∧
    ContDiffAt ℝ 2 (Ψ₁ t) x ∧ ContDiffAt ℝ 2 (Ψ₂ t) x ∧
    deriv (fun s ↦ Ψ₁ s x) t =
      deriv (deriv (Ψ₁ t)) x + (M 0 0 : ℂ) * Ψ₁ t x + (M 0 1 : ℂ) * Ψ₂ t x ∧
    deriv (fun s ↦ Ψ₂ s x) t =
      (δ : ℂ) * deriv (deriv (Ψ₂ t)) x + (M 1 0 : ℂ) * Ψ₁ t x + (M 1 1 : ℂ) * Ψ₂ t x
theorem isLinearizedRD1DSol_def (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) (I : Set ℝ)
    (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) :
    IsLinearizedRD1DSol M δ I Ψ₁ Ψ₂ = (∀ t ∈ I, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ Ψ₁ s x) t ∧ DifferentiableAt ℝ (fun s ↦ Ψ₂ s x) t ∧
      ContDiffAt ℝ 2 (Ψ₁ t) x ∧ ContDiffAt ℝ 2 (Ψ₂ t) x ∧
      deriv (fun s ↦ Ψ₁ s x) t =
        deriv (deriv (Ψ₁ t)) x + (M 0 0 : ℂ) * Ψ₁ t x + (M 0 1 : ℂ) * Ψ₂ t x ∧
      deriv (fun s ↦ Ψ₂ s x) t =
        (δ : ℂ) * deriv (deriv (Ψ₂ t)) x + (M 1 0 : ℂ) * Ψ₁ t x + (M 1 1 : ℂ) * Ψ₂ t x) := rfl
@[simp, grind =] theorem isLinearizedRD1DSol_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    {I : Set ℝ} {Ψ₁ Ψ₂ : ℝ → ℝ → ℂ} :
    IsLinearizedRD1DSol M δ I Ψ₁ Ψ₂ ↔ ∀ t ∈ I, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ Ψ₁ s x) t ∧ DifferentiableAt ℝ (fun s ↦ Ψ₂ s x) t ∧
      ContDiffAt ℝ 2 (Ψ₁ t) x ∧ ContDiffAt ℝ 2 (Ψ₂ t) x ∧
      deriv (fun s ↦ Ψ₁ s x) t =
        deriv (deriv (Ψ₁ t)) x + (M 0 0 : ℂ) * Ψ₁ t x + (M 0 1 : ℂ) * Ψ₂ t x ∧
      deriv (fun s ↦ Ψ₂ s x) t =
        (δ : ℂ) * deriv (deriv (Ψ₂ t)) x + (M 1 0 : ℂ) * Ψ₁ t x + (M 1 1 : ℂ) * Ψ₂ t x := Iff.rfl

/-- Restriction of `IsLinearizedRD1DSol` to `I ⊆ J`. -/
theorem IsLinearizedRD1DSol.mono {M : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ} {I J : Set ℝ}
    {Ψ₁ Ψ₂ : ℝ → ℝ → ℂ} (h : IsLinearizedRD1DSol M δ J Ψ₁ Ψ₂) (hIJ : I ⊆ J) :
    IsLinearizedRD1DSol M δ I Ψ₁ Ψ₂ := fun t ht x ↦ h t (hIJ ht) x

/-- Complex profiles `(Ψ₁, Ψ₂)` solve `IsLinearizedRD1DSol M δ I` if and only if their lifts to
`EuclideanSpace ℝ (Fin 1)` solve `TauCeti.PDE.IsLinearizedComplexRDSol M δ I`. -/
theorem isLinearizedRD1DSol_iff_isLinearizedComplexRDSol (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ)
    (I : Set ℝ) (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) :
    IsLinearizedRD1DSol M δ I Ψ₁ Ψ₂ ↔ TauCeti.PDE.IsLinearizedComplexRDSol M δ I
      (fun t (x : EuclideanSpace ℝ (Fin 1)) ↦ Ψ₁ t (x 0))
      (fun t (x : EuclideanSpace ℝ (Fin 1)) ↦ Ψ₂ t (x 0)) := by
  rw [isLinearizedRD1DSol_iff, TauCeti.PDE.isLinearizedComplexRDSol_iff]
  refine ⟨fun h t ht x ↦ ?_, fun h t ht r ↦ ?_⟩
  · obtain ⟨h1_t, h2_t, h1_x, h2_x, heq1, heq2⟩ := h t ht (x 0)
    have h1_lift := (contDiffAt_comp_proj_zero_iff (Ψ₁ t) x).mpr h1_x
    have h2_lift := (contDiffAt_comp_proj_zero_iff (Ψ₂ t) x).mpr h2_x
    refine ⟨h1_t, h2_t, h1_lift, h2_lift, ?_, ?_⟩
    · rw [laplacian_fin_one_eq_deriv_deriv_normed h1_lift]
      simp only [single_zero_eval]; linear_combination heq1
    · rw [laplacian_fin_one_eq_deriv_deriv_normed h2_lift]
      simp only [single_zero_eval]; linear_combination heq2
  · let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
    obtain ⟨h1_t, h2_t, h1_lift, h2_lift, heq1, heq2⟩ := h t ht x
    have hx0 : x 0 = r := single_zero_eval r
    rw [laplacian_fin_one_eq_deriv_deriv_normed h1_lift] at heq1
    rw [laplacian_fin_one_eq_deriv_deriv_normed h2_lift] at heq2
    have h1_x : ContDiffAt ℝ 2 (Ψ₁ t) r := hx0 ▸ (contDiffAt_comp_proj_zero_iff (Ψ₁ t) x).mp h1_lift
    have h2_x : ContDiffAt ℝ 2 (Ψ₂ t) r := hx0 ▸ (contDiffAt_comp_proj_zero_iff (Ψ₂ t) x).mp h2_lift
    simp only [single_zero_eval, hx0] at h1_t h2_t heq1 heq2
    exact ⟨h1_t, h2_t, h1_x, h2_x, by linear_combination heq1, by linear_combination heq2⟩

/-- Coordinate-slice equivalence between `TauCeti.PDE.IsLinearizedComplexRDSol` on
`EuclideanSpace ℝ (Fin 1)` and `IsLinearizedRD1DSol`. -/
theorem isLinearizedComplexRDSol_fin_one_iff_isLinearizedRD1DSol (M : Matrix (Fin 2) (Fin 2) ℝ)
    (δ : ℝ) (I : Set ℝ) (Φ₁ Φ₂ : ℝ → EuclideanSpace ℝ (Fin 1) → ℂ) :
    TauCeti.PDE.IsLinearizedComplexRDSol M δ I Φ₁ Φ₂ ↔ IsLinearizedRD1DSol M δ I
      (fun t r ↦ Φ₁ t (EuclideanSpace.single 0 r))
      (fun t r ↦ Φ₂ t (EuclideanSpace.single 0 r)) := by
  rw [isLinearizedRD1DSol_iff_isLinearizedComplexRDSol]; simp only [single_zero_apply_zero]

private lemma hasDerivAt_cexp_time (lam c : ℂ) (k x t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * c)
      (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (lam * c)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul lam
  exact ((hlin.cexp.mul_const _).mul_const c).congr_deriv (by ring)

private lemma hasDerivAt_cexp_space (lam c : ℂ) (k t x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * c)
      (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (Complex.I * (k : ℂ) * c)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ)) (Complex.I * (k : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (k : ℂ))
  exact ((hlin.cexp.const_mul (Complex.exp (lam * (t : ℂ)))).mul_const c).congr_deriv (by ring)

private lemma contDiffAt_and_deriv_deriv_cexp_space (lam c : ℂ) (k t x : ℝ) :
    ContDiffAt ℝ 2
      (fun y : ℝ ↦ Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * c)
      x ∧
    deriv (deriv
      (fun y : ℝ ↦ Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * c))
      x = Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (-(k : ℂ) ^ 2 * c) := by
  have hexp_c : ContDiff ℝ ⊤ Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ
  have hc2 : ContDiff ℝ ⊤ (fun y : ℝ ↦ Complex.exp (lam * (t : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * c) :=
    (contDiff_const.mul (hexp_c.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))).mul
      contDiff_const
  have hd1 : deriv
      (fun y : ℝ ↦ Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * c) =
      fun y : ℝ ↦ Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        (Complex.I * (k : ℂ) * c) := funext fun y ↦ (hasDerivAt_cexp_space lam c k t y).deriv
  refine ⟨(hc2.of_le le_top).contDiffAt, ?_⟩
  rw [hd1, (hasDerivAt_cexp_space lam (Complex.I * (k : ℂ) * c) k t x).deriv]
  rw [show Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * c) = Complex.I ^ 2 * (k : ℂ) ^ 2 * c by
    ring, Complex.I_sq]; ring

private lemma dispersionMatrix2D_map_mulVec_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ)
    (w : Fin 2 → ℂ) :
    ((dispersionMatrix2D M δ k).map Complex.ofReal).mulVec w 0 =
      ((M 0 0 : ℂ) - (k : ℂ) ^ 2) * w 0 + (M 0 1 : ℂ) * w 1 ∧
    ((dispersionMatrix2D M δ k).map Complex.ofReal).mulVec w 1 =
      (M 1 0 : ℂ) * w 0 + ((M 1 1 : ℂ) - (δ : ℂ) * (k : ℂ) ^ 2) * w 1 := by
  constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Complex Exponential Plane-Wave Reduction**: `Ψ_j(t, x) = exp(lam * t) * exp(i * k * x) * w j`
solves `IsLinearizedRD1DSol M δ univ` iff
`((dispersionMatrix2D M δ k).map Complex.ofReal).mulVec w = lam • w`. -/
theorem isLinearizedRD1DSol_exp_fourier_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ)
    (lam : ℂ) (w : Fin 2 → ℂ) :
    IsLinearizedRD1DSol M δ Set.univ
      (fun t x ↦ Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * w 0)
      (fun t x ↦ Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * w 1) ↔
      ((dispersionMatrix2D M δ k).map Complex.ofReal).mulVec w = lam • w := by
  obtain ⟨hm0, hm1⟩ := dispersionMatrix2D_map_mulVec_apply M δ k w
  rw [isLinearizedRD1DSol_iff, funext_iff, Fin.forall_fin_two, hm0, hm1]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h ↦ ?_, fun ⟨hw0, hw1⟩ t _ x ↦ ?_⟩
  · obtain ⟨_, _, _, _, heq1, heq2⟩ := h 0 (mem_univ 0) 0
    rw [(hasDerivAt_cexp_time lam (w 0) k 0 0).deriv,
      (contDiffAt_and_deriv_deriv_cexp_space lam (w 0) k 0 0).2] at heq1
    rw [(hasDerivAt_cexp_time lam (w 1) k 0 0).deriv,
      (contDiffAt_and_deriv_deriv_cexp_space lam (w 1) k 0 0).2] at heq2
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq1 heq2
    exact ⟨by linear_combination -heq1, by linear_combination -heq2⟩
  · refine ⟨(hasDerivAt_cexp_time lam (w 0) k x t).differentiableAt,
      (hasDerivAt_cexp_time lam (w 1) k x t).differentiableAt,
      (contDiffAt_and_deriv_deriv_cexp_space lam (w 0) k t x).1,
      (contDiffAt_and_deriv_deriv_cexp_space lam (w 1) k t x).1, ?_, ?_⟩
    · rw [(hasDerivAt_cexp_time lam (w 0) k x t).deriv,
        (contDiffAt_and_deriv_deriv_cexp_space lam (w 0) k t x).2]
      linear_combination
        -(Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) * hw0
    · rw [(hasDerivAt_cexp_time lam (w 1) k x t).deriv,
        (contDiffAt_and_deriv_deriv_cexp_space lam (w 1) k t x).2]
      linear_combination
        -(Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) * hw1

/-- Pointwise nonlinear reaction-diffusion PDE residual
`(∂_t u - ∂_x^2 u - f(u, v), ∂_t v - δ ∂_x^2 v - g(u, v))` at `(t, x)`. -/
noncomputable def pdeResidual1D (f g : ℝ × ℝ → ℝ) (δ : ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ × ℝ :=
  (deriv (fun s ↦ u s x) t - (deriv (deriv (u t)) x + f (u t x, v t x)),
   deriv (fun s ↦ v s x) t - (δ * deriv (deriv (v t)) x + g (u t x, v t x)))
theorem pdeResidual1D_def (f g : ℝ × ℝ → ℝ) (δ : ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    pdeResidual1D f g δ u v t x =
      (deriv (fun s ↦ u s x) t - (deriv (deriv (u t)) x + f (u t x, v t x)),
       deriv (fun s ↦ v s x) t - (δ * deriv (deriv (v t)) x + g (u t x, v t x))) := rfl
@[simp, grind =] theorem pdeResidual1D_apply (f g : ℝ × ℝ → ℝ) (δ : ℝ) (u v : ℝ → ℝ → ℝ)
    (t x : ℝ) :
    pdeResidual1D f g δ u v t x =
      (deriv (fun s ↦ u s x) t - (deriv (deriv (u t)) x + f (u t x, v t x)),
       deriv (fun s ↦ v s x) t - (δ * deriv (deriv (v t)) x + g (u t x, v t x))) := rfl

/-- `IsReactionDiffusion1DSol` holds iff `(u, v)` has `C^{1,2}` regularity and
`pdeResidual1D = 0`. -/
theorem isReactionDiffusion1DSol_iff_pdeResidual1D_eq_zero (f g : ℝ × ℝ → ℝ) (δ : ℝ) (I : Set ℝ)
    (u v : ℝ → ℝ → ℝ) :
    IsReactionDiffusion1DSol f g δ I u v ↔ ∀ t ∈ I, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧ pdeResidual1D f g δ u v t x = 0 := by
  rw [isReactionDiffusion1DSol_iff]
  refine forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ ?_
  simp only [pdeResidual1D_apply, Prod.mk_eq_zero, sub_eq_zero]

private lemma deriv_perturbed_cos_time (u₀ ε μ k x w₀ t : ℝ) :
    deriv (fun s : ℝ ↦ u₀ + ε * (Real.exp (μ * s) * Real.cos (k * x) * w₀)) t =
      ε * (Real.exp (μ * t) * Real.cos (k * x) * (μ * w₀)) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by simpa using (hasDerivAt_id t).const_mul μ
  have hd : HasDerivAt (fun s : ℝ ↦ u₀ + ε * (Real.exp (μ * s) * Real.cos (k * x) * w₀))
      (ε * (Real.exp (μ * t) * Real.cos (k * x) * (μ * w₀))) t :=
    ((((hlin.exp.mul_const (Real.cos (k * x))).mul_const w₀).const_mul ε).const_add u₀).congr_deriv
      (by ring)
  exact hd.deriv

private lemma deriv_deriv_perturbed_cos_space (u₀ ε μ k t w₀ x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ u₀ + ε * (Real.exp (μ * t) * Real.cos (k * y) * w₀))) x =
      ε * (Real.exp (μ * t) * Real.cos (k * x) * (-k ^ 2 * w₀)) := by
  have hd1 : deriv (fun y : ℝ ↦ u₀ + ε * (Real.exp (μ * t) * Real.cos (k * y) * w₀)) =
      fun y : ℝ ↦ ε * (Real.exp (μ * t) * (-k * Real.sin (k * y)) * w₀) := funext fun y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ k * z) k y := by simpa using (hasDerivAt_id y).const_mul k
    have hd : HasDerivAt (fun z : ℝ ↦ u₀ + ε * (Real.exp (μ * t) * Real.cos (k * z) * w₀))
        (ε * (Real.exp (μ * t) * (-k * Real.sin (k * y)) * w₀)) y :=
      ((((hlin.cos.const_mul (Real.exp (μ * t))).mul_const w₀).const_mul ε).const_add u₀
        |>.congr_deriv (by ring))
    exact hd.deriv
  have hlin : HasDerivAt (fun z : ℝ ↦ k * z) k x := by simpa using (hasDerivAt_id x).const_mul k
  have hd2 : HasDerivAt (fun y : ℝ ↦ ε * (Real.exp (μ * t) * (-k * Real.sin (k * y)) * w₀))
      (ε * (Real.exp (μ * t) * Real.cos (k * x) * (-k ^ 2 * w₀))) x :=
    ((((hlin.sin.const_mul (-k)).const_mul (Real.exp (μ * t))).mul_const w₀).const_mul ε
      |>.congr_deriv (by ring))
  rw [hd1, hd2.deriv]

/-- **First-Order Nonlinear Perturbation Linearization**: differentiating `pdeResidual1D` at `ε = 0`
along `pt + ε • (exp(μ * t) * cos(k * x)) • w` yields
`exp(μ * t) * cos(k * x) • (μ • w - dispersionMatrix2D (reactionJacobian f g pt) δ k *ᵥ w)`. -/
theorem hasDerivAt_pdeResidual_perturbation {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt)
    (δ μ k : ℝ) (w : Fin 2 → ℝ) (t x : ℝ) :
    let m := Real.exp (μ * t) * Real.cos (k * x)
    let r := μ • w - dispersionMatrix2D (reactionJacobian f g pt) δ k *ᵥ w
    HasDerivAt
      (fun ε : ℝ ↦ pdeResidual1D f g δ
        (fun s y ↦ pt.1 + ε * (Real.exp (μ * s) * Real.cos (k * y) * w 0))
        (fun s y ↦ pt.2 + ε * (Real.exp (μ * s) * Real.cos (k * y) * w 1)) t x)
      (m * r 0, m * r 1) 0 := by
  intro m r
  have heval : (fun ε : ℝ ↦ pdeResidual1D f g δ
        (fun s y ↦ pt.1 + ε * (Real.exp (μ * s) * Real.cos (k * y) * w 0))
        (fun s y ↦ pt.2 + ε * (Real.exp (μ * s) * Real.cos (k * y) * w 1)) t x) =
      fun ε : ℝ ↦
        (ε * (m * (μ * w 0)) - (ε * (m * (-k ^ 2 * w 0)) +
            f (pt.1 + ε * (m * w 0), pt.2 + ε * (m * w 1))),
         ε * (m * (μ * w 1)) - (δ * (ε * (m * (-k ^ 2 * w 1))) +
            g (pt.1 + ε * (m * w 0), pt.2 + ε * (m * w 1)))) := by
    funext ε; dsimp only [pdeResidual1D_apply, m]
    rw [deriv_perturbed_cos_time, deriv_perturbed_cos_time,
      deriv_deriv_perturbed_cos_space, deriv_deriv_perturbed_cos_space]
  rw [heval]
  have hlin0 : ∀ c : ℝ, HasDerivAt (fun ε : ℝ ↦ ε * c) c 0 := fun c ↦ by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const c
  have hbase : (pt.1 + 0 * (m * w 0), pt.2 + 0 * (m * w 1)) = pt := by simp [Prod.mk.eta]
  have hp : (m * w 0, m * w 1) =
      (m * w 0) • ((1 : ℝ), (0 : ℝ)) + (m * w 1) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hc_pair := ((hlin0 (m * w 0)).const_add pt.1).prodMk ((hlin0 (m * w 1)).const_add pt.2)
  have hf_d : HasDerivAt (fun ε : ℝ ↦ f (pt.1 + ε * (m * w 0), pt.2 + ε * (m * w 1)))
      (reactionJacobian f g pt 0 0 * (m * w 0) + reactionJacobian f g pt 0 1 * (m * w 1)) 0 := by
    refine ((hbase.symm ▸ hf).hasFDerivAt.comp_hasDerivAt 0 hc_pair).congr_deriv ?_
    rw [hp, (fderiv ℝ f _).map_add, (fderiv ℝ f _).map_smul, (fderiv ℝ f _).map_smul, hbase]
    simp [mul_comm]
  have hg_d : HasDerivAt (fun ε : ℝ ↦ g (pt.1 + ε * (m * w 0), pt.2 + ε * (m * w 1)))
      (reactionJacobian f g pt 1 0 * (m * w 0) + reactionJacobian f g pt 1 1 * (m * w 1)) 0 := by
    refine ((hbase.symm ▸ hg).hasFDerivAt.comp_hasDerivAt 0 hc_pair).congr_deriv ?_
    rw [hp, (fderiv ℝ g _).map_add, (fderiv ℝ g _).map_smul, (fderiv ℝ g _).map_smul, hbase]
    simp [mul_comm]
  refine (((hlin0 (m * (μ * w 0))).sub ((hlin0 (m * (-k ^ 2 * w 0))).add hf_d)).congr_deriv
    ?_).prodMk (((hlin0 (m * (μ * w 1))).sub
      (((hlin0 (m * (-k ^ 2 * w 1))).const_mul δ).add hg_d)).congr_deriv ?_)
  · dsimp [r]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · dsimp [r]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- For differentiable `(f, g)` at `pt`, the perturbation `pt + ε • (exp(μ t) cos(k x)) • w` has
vanishing zeroth- and first-order PDE residuals at `ε = 0` iff `IsHomogeneousSteadyState f g pt`
and `dispersionMatrix2D (reactionJacobian f g pt) δ k *ᵥ w = μ • w`. -/
theorem pdeResidual_perturbation_deriv_eq_zero_iff {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) (δ μ k : ℝ) (w : Fin 2 → ℝ) :
    ((∀ t x : ℝ, pdeResidual1D f g δ
        (fun s y ↦ pt.1 + (0 : ℝ) * (Real.exp (μ * s) * Real.cos (k * y) * w 0))
        (fun s y ↦ pt.2 + (0 : ℝ) * (Real.exp (μ * s) * Real.cos (k * y) * w 1)) t x = 0) ∧
      ∀ t x : ℝ, deriv (fun ε : ℝ ↦ pdeResidual1D f g δ
        (fun s y ↦ pt.1 + ε * (Real.exp (μ * s) * Real.cos (k * y) * w 0))
        (fun s y ↦ pt.2 + ε * (Real.exp (μ * s) * Real.cos (k * y) * w 1)) t x) 0 = 0) ↔
      IsHomogeneousSteadyState f g pt ∧
        dispersionMatrix2D (reactionJacobian f g pt) δ k *ᵥ w = μ • w := by
  have hd_eq : ∀ t x : ℝ, deriv (fun ε : ℝ ↦ pdeResidual1D f g δ
      (fun s y ↦ pt.1 + ε * (Real.exp (μ * s) * Real.cos (k * y) * w 0))
      (fun s y ↦ pt.2 + ε * (Real.exp (μ * s) * Real.cos (k * y) * w 1)) t x) 0 =
      (let m := Real.exp (μ * t) * Real.cos (k * x)
       let r := μ • w - dispersionMatrix2D (reactionJacobian f g pt) δ k *ᵥ w
       (m * r 0, m * r 1)) :=
    fun t x ↦ (hasDerivAt_pdeResidual_perturbation hf hg δ μ k w t x).deriv
  refine ⟨fun ⟨h0, hd⟩ ↦ ⟨?_, ?_⟩, fun ⟨hpt, heig⟩ ↦ ⟨fun t x ↦ ?_, fun t x ↦ ?_⟩⟩
  · simpa [pdeResidual1D_apply, deriv_const', Prod.mk.eta, IsHomogeneousSteadyState] using h0 0 0
  · have hd00 := hd 0 0; rw [hd_eq 0 0] at hd00
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, one_mul, Prod.mk_eq_zero] at hd00
    exact (sub_eq_zero.mp (funext (Fin.forall_fin_two.mpr hd00))).symm
  · simp [pdeResidual1D_apply, deriv_const', Prod.mk.eta, hpt.1, hpt.2]
  · rw [hd_eq t x, heig, sub_self]; simp

/-- Zero-flux Neumann perturbation mode `pt + ε • (exp(μ * t) * neumannCosMode L n x) • w` on
`[0, L]` (`0 < L`) satisfies homogeneous Neumann boundary conditions for every `(ε, t)` and
vanishes to zeroth and first order in `ε` at `ε = 0` iff `IsHomogeneousSteadyState f g pt` and `w`
is an eigenvector of `dispersionMatrix2D` at wavenumber `n * π / L`. -/
theorem pdeResidual_neumannCosMode_zero_flux_and_iff {f g : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt)
    {L : ℝ} (hL : 0 < L) (n : ℕ) (δ μ : ℝ) (w : Fin 2 → ℝ) :
    let k_n := (n : ℝ) * Real.pi / L
    let u_p := fun ε s y ↦ pt.1 + ε * (Real.exp (μ * s) * TauCeti.PDE.neumannCosMode L n y * w 0)
    let v_p := fun ε s y ↦ pt.2 + ε * (Real.exp (μ * s) * TauCeti.PDE.neumannCosMode L n y * w 1)
    (∀ ε t : ℝ, deriv (u_p ε t) 0 = 0 ∧ deriv (u_p ε t) L = 0 ∧
      deriv (v_p ε t) 0 = 0 ∧ deriv (v_p ε t) L = 0) ∧
    (((∀ t x : ℝ, pdeResidual1D f g δ (u_p 0) (v_p 0) t x = 0) ∧
      ∀ t x : ℝ, deriv (fun ε : ℝ ↦ pdeResidual1D f g δ (u_p ε) (v_p ε) t x) 0 = 0) ↔
      IsHomogeneousSteadyState f g pt ∧
        dispersionMatrix2D (reactionJacobian f g pt) δ k_n *ᵥ w = μ • w) := by
  intro k_n u_p v_p
  have hbc_aux : ∀ u₀ c : ℝ,
      deriv (fun y : ℝ ↦ u₀ + c * TauCeti.PDE.neumannCosMode L n y) 0 = 0 ∧
      deriv (fun y : ℝ ↦ u₀ + c * TauCeti.PDE.neumannCosMode L n y) L = 0 := fun u₀ c ↦ by
    have hdiff : Differentiable ℝ (TauCeti.PDE.neumannCosMode L n) :=
      (TauCeti.PDE.contDiff_neumannCosMode L n).differentiable (by simp)
    exact ⟨by rw [deriv_const_add, deriv_const_mul _ (hdiff 0),
        TauCeti.PDE.deriv_neumannCosMode_zero, mul_zero],
      by rw [deriv_const_add, deriv_const_mul _ (hdiff L),
        TauCeti.PDE.deriv_neumannCosMode_self hL, mul_zero]⟩
  refine ⟨fun ε t ↦ ?_, pdeResidual_perturbation_deriv_eq_zero_iff hf hg δ μ k_n w⟩
  have hu : u_p ε t = fun y ↦ pt.1 + (ε * Real.exp (μ * t) * w 0) *
      TauCeti.PDE.neumannCosMode L n y := by funext y; dsimp [u_p]; ring
  have hv : v_p ε t = fun y ↦ pt.2 + (ε * Real.exp (μ * t) * w 1) *
      TauCeti.PDE.neumannCosMode L n y := by funext y; dsimp [v_p]; ring
  rw [hu, hv]; exact ⟨(hbc_aux _ _).1, (hbc_aux _ _).2, (hbc_aux _ _).1, (hbc_aux _ _).2⟩

/-! ### 3. Characteristic Equation, Dispersion Branches, Stability, and Critical Wavenumbers -/

private lemma dispersionMatrix2D_map_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionMatrix2D M δ k).map Complex.ofReal =
      M.map Complex.ofReal - ((k ^ 2 : ℝ) : ℂ) • Matrix.diagonal ![1, (δ : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dispersionMatrix2D_def, mul_comm]

private lemma exists_ne_zero_mulVec_eq_zero_fin_two_complex (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ B.mulVec w = 0) ↔ B.det = 0 := by
  rw [Matrix.det_fin_two]; refine ⟨fun ⟨w, hw, hBw⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · have h0 := congrFun hBw 0; have h1 := congrFun hBw 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.zero_apply] at h0 h1
    have hd0 : (B 0 0 * B 1 1 - B 0 1 * B 1 0) * w 0 = 0 := by
      linear_combination B 1 1 * h0 - B 0 1 * h1
    have hd1 : (B 0 0 * B 1 1 - B 0 1 * B 1 0) * w 1 = 0 := by
      linear_combination B 0 0 * h1 - B 1 0 * h0
    by_contra hne; exact hw (funext (Fin.forall_fin_two.mpr
      ⟨(mul_eq_zero.mp hd0).resolve_left hne, (mul_eq_zero.mp hd1).resolve_left hne⟩))
  · by_cases hrow0 : B 0 0 = 0 ∧ B 0 1 = 0
    · by_cases hrow1 : B 1 0 = 0 ∧ B 1 1 = 0
      · exact ⟨![1, 0], fun hc ↦ one_ne_zero (congrFun hc 0), funext (Fin.forall_fin_two.mpr
          ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2],
           by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow1.1, hrow1.2]⟩)⟩
      · exact ⟨![-B 1 1, B 1 0], fun hc ↦ hrow1 ⟨congrFun hc 1, neg_eq_zero.mp (congrFun hc 0)⟩,
          funext (Fin.forall_fin_two.mpr
            ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2],
             by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩)⟩
    · refine ⟨![-B 0 1, B 0 0], fun hc ↦ hrow0 ⟨congrFun hc 1, neg_eq_zero.mp (congrFun hc 0)⟩,
        funext (Fin.forall_fin_two.mpr
          ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring, ?_⟩)⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
      linear_combination hdet

/-- Equivalence between `((dispersionMatrix2D M δ k).map Complex.ofReal).charpoly.eval lam = 0`
and `TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam`. -/
theorem charpoly_dispersionMatrix2D_eval_eq_zero_iff_isDispersionRoot
    (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) (lam : ℂ) :
    ((dispersionMatrix2D M δ k).map Complex.ofReal).charpoly.eval lam = 0 ↔
      TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam := by
  rw [dispersionMatrix2D_map_eq, ← TauCeti.PDE.isDispersionRoot_iff_charpoly]

/-- `TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam` holds iff `lam` satisfies the explicit
wavenumber-dependent quadratic characteristic equation. -/
theorem isDispersionRoot_sq_iff_charEq (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) (lam : ℂ) :
    TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam ↔
      lam ^ 2 + lam * (-(M 0 0 : ℂ) - (M 1 1 : ℂ) + (1 + (δ : ℂ)) * (k : ℂ) ^ 2) +
        ((M 0 0 : ℂ) - (k : ℂ) ^ 2) * ((M 1 1 : ℂ) - (δ : ℂ) * (k : ℂ) ^ 2) -
        (M 0 1 : ℂ) * (M 1 0 : ℂ) = 0 := by
  rw [TauCeti.PDE.isDispersionRoot_iff, TauCeti.PDE.dispersionAlpha_apply,
    TauCeti.PDE.dispersionBeta_apply, Matrix.trace_fin_two, Matrix.det_fin_two]
  push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Explicit quadratic characteristic equation for `dispersionMatrix2D M δ k`. -/
theorem charpoly_dispersionMatrix2D_eval_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ)
    (lam : ℂ) :
    ((dispersionMatrix2D M δ k).map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam ^ 2 + lam * (-(M 0 0 : ℂ) - (M 1 1 : ℂ) + (1 + (δ : ℂ)) * (k : ℂ) ^ 2) +
        ((M 0 0 : ℂ) - (k : ℂ) ^ 2) * ((M 1 1 : ℂ) - (δ : ℂ) * (k : ℂ) ^ 2) -
        (M 0 1 : ℂ) * (M 1 0 : ℂ) = 0 :=
  (charpoly_dispersionMatrix2D_eval_eq_zero_iff_isDispersionRoot M δ k lam).trans
    (isDispersionRoot_sq_iff_charEq M δ k lam)

/-- A nonzero eigenvector `w ≠ 0` satisfies
`((dispersionMatrix2D M δ k).map Complex.ofReal).mulVec w = lam • w` iff `lam` is a root of
`((dispersionMatrix2D M δ k).map Complex.ofReal).charpoly`. -/
theorem exists_ne_zero_mulVec_dispersionMatrix2D_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ)
    (lam : ℂ) :
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      ((dispersionMatrix2D M δ k).map Complex.ofReal).mulVec w = lam • w) ↔
      ((dispersionMatrix2D M δ k).map Complex.ofReal).charpoly.eval lam = 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    (dispersionMatrix2D M δ k).map Complex.ofReal - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have heig : ∀ w : Fin 2 → ℂ,
      (((dispersionMatrix2D M δ k).map Complex.ofReal).mulVec w = lam • w) ↔ B.mulVec w = 0 := by
    intro w; obtain ⟨hm0, hm1⟩ := dispersionMatrix2D_map_mulVec_apply M δ k w
    rw [funext_iff, funext_iff, Fin.forall_fin_two, Fin.forall_fin_two, hm0, hm1]
    simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, dispersionMatrix2D_apply_00,
      dispersionMatrix2D_apply_01, dispersionMatrix2D_apply_10, dispersionMatrix2D_apply_11,
      ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, Pi.smul_apply, Pi.zero_apply,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩
  simp_rw [heig]
  rw [exists_ne_zero_mulVec_eq_zero_fin_two_complex B,
    charpoly_dispersionMatrix2D_eval_eq_zero_iff_isDispersionRoot,
    TauCeti.PDE.isDispersionRoot_iff_det_eq_zero]
  have hB : B = M.map Complex.ofReal - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((k ^ 2 : ℝ) : ℂ) • Matrix.diagonal ![1, (δ : ℂ)] := by
    dsimp [B]; rw [dispersionMatrix2D_map_eq]; ext i j; simp; ring
  rw [hB]

/-- A nonzero Fourier eigenmode solves `IsLinearizedRD1DSol M δ univ` with growth rate `lam` and
wavenumber `k` if and only if `TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam`. -/
theorem exists_ne_zero_isLinearizedRD1DSol_exp_fourier_iff (M : Matrix (Fin 2) (Fin 2) ℝ)
    (δ k : ℝ) (lam : ℂ) :
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ IsLinearizedRD1DSol M δ Set.univ
      (fun t x ↦ Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * w 0)
      (fun t x ↦
        Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * w 1)) ↔
      TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam := by
  simp_rw [isLinearizedRD1DSol_exp_fourier_iff]
  exact (exists_ne_zero_mulVec_dispersionMatrix2D_iff M δ k lam).trans
    (charpoly_dispersionMatrix2D_eval_eq_zero_iff_isDispersionRoot M δ k lam)

/-- Upper dispersion eigenvalue branch `λ_+(k) = TauCeti.PDE.dispersionRootPlus M δ (k ^ 2)`. -/
noncomputable def dispersionEigenvaluePlus (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) : ℂ :=
  TauCeti.PDE.dispersionRootPlus M δ (k ^ 2)
theorem dispersionEigenvaluePlus_def (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionEigenvaluePlus M δ k = TauCeti.PDE.dispersionRootPlus M δ (k ^ 2) := rfl
@[simp, grind =] theorem dispersionEigenvaluePlus_re (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionEigenvaluePlus M δ k).re = (TauCeti.PDE.dispersionAlpha M δ (k ^ 2) +
      Real.sqrt (max (TauCeti.PDE.dispersionDisc M δ (k ^ 2)) 0)) / 2 :=
  TauCeti.PDE.dispersionRootPlus_re M δ (k ^ 2)
@[simp, grind =] theorem dispersionEigenvaluePlus_im (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionEigenvaluePlus M δ k).im =
      Real.sqrt (max (-TauCeti.PDE.dispersionDisc M δ (k ^ 2)) 0) / 2 :=
  TauCeti.PDE.dispersionRootPlus_im M δ (k ^ 2)
@[simp, grind =] theorem dispersionEigenvaluePlus_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionEigenvaluePlus M δ (-k) = dispersionEigenvaluePlus M δ k := by
  simp [dispersionEigenvaluePlus_def]

/-- Lower dispersion eigenvalue branch `λ_-(k) = TauCeti.PDE.dispersionRootMinus M δ (k ^ 2)`. -/
noncomputable def dispersionEigenvalueMinus (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) : ℂ :=
  TauCeti.PDE.dispersionRootMinus M δ (k ^ 2)
theorem dispersionEigenvalueMinus_def (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionEigenvalueMinus M δ k = TauCeti.PDE.dispersionRootMinus M δ (k ^ 2) := rfl
@[simp, grind =] theorem dispersionEigenvalueMinus_re (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionEigenvalueMinus M δ k).re = (TauCeti.PDE.dispersionAlpha M δ (k ^ 2) -
      Real.sqrt (max (TauCeti.PDE.dispersionDisc M δ (k ^ 2)) 0)) / 2 :=
  TauCeti.PDE.dispersionRootMinus_re M δ (k ^ 2)
@[simp, grind =] theorem dispersionEigenvalueMinus_im (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    (dispersionEigenvalueMinus M δ k).im =
      -Real.sqrt (max (-TauCeti.PDE.dispersionDisc M δ (k ^ 2)) 0) / 2 :=
  TauCeti.PDE.dispersionRootMinus_im M δ (k ^ 2)
@[simp, grind =] theorem dispersionEigenvalueMinus_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dispersionEigenvalueMinus M δ (-k) = dispersionEigenvalueMinus M δ k := by
  simp [dispersionEigenvalueMinus_def]

/-- Dominant perturbation growth rate `Re(λ_+(k))` at wavenumber `k`. -/
noncomputable def dominantGrowthRate2D (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) : ℝ :=
  (dispersionEigenvaluePlus M δ k).re
theorem dominantGrowthRate2D_def (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dominantGrowthRate2D M δ k = (dispersionEigenvaluePlus M δ k).re := rfl
@[grind =] theorem dominantGrowthRate2D_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dominantGrowthRate2D M δ k = (TauCeti.PDE.dispersionAlpha M δ (k ^ 2) +
      Real.sqrt (max (TauCeti.PDE.dispersionDisc M δ (k ^ 2)) 0)) / 2 :=
  dispersionEigenvaluePlus_re M δ k
@[simp, grind =] theorem dominantGrowthRate2D_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dominantGrowthRate2D M δ (-k) = dominantGrowthRate2D M δ k := by
  rw [dominantGrowthRate2D_def, dispersionEigenvaluePlus_neg, ← dominantGrowthRate2D_def]

/-- Evenness symmetry `dominantGrowthRate2D M δ |k| = dominantGrowthRate2D M δ k`. -/
theorem dominantGrowthRate2D_abs (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dominantGrowthRate2D M δ |k| = dominantGrowthRate2D M δ k := by
  rcases le_or_gt 0 k with hk | hk <;> [rw [abs_of_nonneg hk]; rw [abs_of_neg hk]]
  exact dominantGrowthRate2D_neg M δ k

/-- Complex eigenvalues of `dispersionMatrix2D M δ k` are `dispersionEigenvaluePlus` and
`dispersionEigenvalueMinus`. -/
theorem charpoly_dispersionMatrix2D_eq_zero_iff_eq_eigenvalues (M : Matrix (Fin 2) (Fin 2) ℝ)
    (δ k : ℝ) (lam : ℂ) :
    ((dispersionMatrix2D M δ k).map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = dispersionEigenvaluePlus M δ k ∨ lam = dispersionEigenvalueMinus M δ k := by
  rw [charpoly_dispersionMatrix2D_eval_eq_zero_iff_isDispersionRoot,
    TauCeti.PDE.isDispersionRoot_iff_eq_roots, dispersionEigenvaluePlus_def,
    dispersionEigenvalueMinus_def]

/-- `dominantGrowthRate2D` dominates the real part of the lower dispersion branch. -/
theorem dispersionEigenvalueMinus_re_le_dominantGrowthRate2D (M : Matrix (Fin 2) (Fin 2) ℝ)
    (δ k : ℝ) : (dispersionEigenvalueMinus M δ k).re ≤ dominantGrowthRate2D M δ k :=
  TauCeti.PDE.dispersionRootMinus_re_le_dispersionRootPlus_re M δ (k ^ 2)

/-- `dominantGrowthRate2D` bounds the real part of every dispersion root at wavenumber `k`. -/
theorem re_le_dominantGrowthRate2D_of_isDispersionRoot {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k : ℝ}
    {lam : ℂ} (hlam : TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam) :
    lam.re ≤ dominantGrowthRate2D M δ k := by
  rcases (TauCeti.PDE.isDispersionRoot_iff_eq_roots M δ (k ^ 2) lam).mp hlam with rfl | rfl
  · exact le_rfl
  · exact TauCeti.PDE.dispersionRootMinus_re_le_dispersionRootPlus_re M δ (k ^ 2)

/-- `dominantGrowthRate2D M δ k` is the exact maximum real part of all complex eigenvalues of
`dispersionMatrix2D M δ k`, attained by `dispersionEigenvaluePlus M δ k`. -/
theorem isGreatest_re_charpoly_dispersionMatrix2D (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    IsGreatest {r : ℝ | ∃ lam : ℂ,
      ((dispersionMatrix2D M δ k).map Complex.ofReal).charpoly.eval lam = 0 ∧ lam.re = r}
      (dominantGrowthRate2D M δ k) := by
  refine ⟨⟨dispersionEigenvaluePlus M δ k,
    (charpoly_dispersionMatrix2D_eq_zero_iff_eq_eigenvalues M δ k _).mpr (Or.inl rfl), rfl⟩, ?_⟩
  rintro r ⟨lam, hchar, rfl⟩
  exact re_le_dominantGrowthRate2D_of_isDispersionRoot
    ((charpoly_dispersionMatrix2D_eval_eq_zero_iff_isDispersionRoot M δ k lam).mp hchar)

/-- Continuity of `k ↦ dominantGrowthRate2D M δ k` on `ℝ`. -/
theorem continuous_dominantGrowthRate2D (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) :
    Continuous (dominantGrowthRate2D M δ) := by
  have heq : dominantGrowthRate2D M δ = fun k : ℝ ↦
      ((M.trace - k ^ 2 * (1 + δ)) + Real.sqrt (max ((M.trace - k ^ 2 * (1 + δ)) ^ 2 -
        4 * (δ * (k ^ 2) ^ 2 - (δ * M 0 0 + M 1 1) * k ^ 2 + M.det)) 0)) / 2 := funext fun k ↦ by
    rw [dominantGrowthRate2D_eq, TauCeti.PDE.dispersionDisc_def,
      TauCeti.PDE.dispersionAlpha_def, TauCeti.PDE.dispersionBeta_def]
  rw [heq]; fun_prop

/-- Linear dispersion stability predicate: every wavenumber `k : ℝ` has `Re(lam) < 0`. -/
def IsDispersionStable (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) : Prop :=
  ∀ k : ℝ, ∀ lam : ℂ, TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam → lam.re < 0
theorem isDispersionStable_def (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) :
    IsDispersionStable M δ =
      (∀ k : ℝ, ∀ lam : ℂ, TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam → lam.re < 0) := rfl
@[simp, grind =] theorem isDispersionStable_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ} :
    IsDispersionStable M δ ↔
      ∀ k : ℝ, ∀ lam : ℂ, TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam → lam.re < 0 := Iff.rfl

/-- `IsDispersionStable M δ` holds iff `dominantGrowthRate2D M δ k < 0` for all `k ≥ 0`. -/
theorem isDispersionStable_iff_dominantGrowthRate2D_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) :
    IsDispersionStable M δ ↔ ∀ k ≥ 0, dominantGrowthRate2D M δ k < 0 := by
  rw [isDispersionStable_iff]
  exact ⟨fun h k _ ↦ h k (dispersionEigenvaluePlus M δ k)
    ((TauCeti.PDE.isDispersionRoot_iff_eq_roots M δ (k ^ 2) _).mpr (Or.inl rfl)),
    fun h k lam hlam ↦ (re_le_dominantGrowthRate2D_of_isDispersionRoot hlam).trans_lt
      ((dominantGrowthRate2D_abs M δ k).symm.trans_lt (h |k| (abs_nonneg k)))⟩

/-- **Routh–Hurwitz Characterization of Dispersion Stability**: for `0 < δ`, `(M, δ)` is
dispersion-stable across all wavenumbers iff `M.trace < 0`, `0 < M.det`, and Turing destabilization
is absent (`δ * M 0 0 + M 1 1 ≤ 0 ∨ (δ * M 0 0 + M 1 1) ^ 2 < 4 * δ * M.det`). -/
theorem isDispersionStable_iff_routhHurwitz {M : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ} (hδ : 0 < δ) :
    IsDispersionStable M δ ↔ M.trace < 0 ∧ 0 < M.det ∧
      (δ * M 0 0 + M 1 1 ≤ 0 ∨ (δ * M 0 0 + M 1 1) ^ 2 < 4 * δ * M.det) := by
  have hquad : ∀ k : ℝ, (∀ lam : ℂ, TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam → lam.re < 0) ↔
      TauCeti.PDE.dispersionAlpha M δ (k ^ 2) < 0 ∧
        0 < TauCeti.PDE.dispersionBeta M δ (k ^ 2) := fun k ↦ by
    have hrh := ODE.forall_re_neg_of_quadratic_iff
      (-TauCeti.PDE.dispersionAlpha M δ (k ^ 2)) (TauCeti.PDE.dispersionBeta M δ (k ^ 2))
    have hcast : (∀ lam : ℂ, lam ^ 2 + ((-TauCeti.PDE.dispersionAlpha M δ (k ^ 2) : ℝ) : ℂ) * lam +
        ((TauCeti.PDE.dispersionBeta M δ (k ^ 2) : ℝ) : ℂ) = 0 → lam.re < 0) ↔
        ∀ lam : ℂ, TauCeti.PDE.IsDispersionRoot M δ (k ^ 2) lam → lam.re < 0 := by
      simp only [TauCeti.PDE.isDispersionRoot_iff, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    rw [hcast] at hrh; simpa only [neg_pos] using hrh
  rw [isDispersionStable_iff]; simp_rw [hquad]
  refine ⟨fun h ↦ ?_, fun ⟨htr, hdet, htur⟩ k ↦ ?_⟩
  · obtain ⟨hα0, hβ0⟩ := h 0
    rw [TauCeti.PDE.dispersionAlpha_def] at hα0; rw [TauCeti.PDE.dispersionBeta_def] at hβ0
    refine ⟨by linarith, by linarith, ?_⟩
    rcases le_or_gt (δ * M 0 0 + M 1 1) 0 with hle | hgt
    · exact Or.inl hle
    · right
      let κ_min : ℝ := (δ * M 0 0 + M 1 1) / (2 * δ)
      have hκ_pos : 0 < κ_min := div_pos hgt (by positivity)
      have hk_min := (h (Real.sqrt κ_min)).2
      rw [Real.sq_sqrt hκ_pos.le, TauCeti.PDE.dispersionBeta_at_min hδ, sub_pos,
        div_lt_iff₀ (by positivity : 0 < 4 * δ)] at hk_min; linarith
  · refine ⟨by rw [TauCeti.PDE.dispersionAlpha_def]; nlinarith [sq_nonneg k], ?_⟩
    rcases htur with hle | hlt
    · rw [TauCeti.PDE.dispersionBeta_def]; nlinarith [sq_nonneg k, sq_nonneg (k ^ 2)]
    · have hmin : 0 < TauCeti.PDE.dispersionBeta M δ ((δ * M 0 0 + M 1 1) / (2 * δ)) := by
        rw [TauCeti.PDE.dispersionBeta_at_min hδ, sub_pos,
          div_lt_iff₀ (by positivity : 0 < 4 * δ)]; linarith
      exact hmin.trans_le (TauCeti.PDE.dispersionBeta_ge_min hδ (k ^ 2))

/-- Critical destabilizing wavenumber predicate: `0 ≤ k_c`, `dominantGrowthRate2D M δ k_c = 0`,
and `dominantGrowthRate2D M δ k ≤ 0` for all `k ≥ 0`. -/
def IsCriticalBifurcationWavenumber (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k_c : ℝ) : Prop :=
  0 ≤ k_c ∧ dominantGrowthRate2D M δ k_c = 0 ∧ ∀ k ≥ 0, dominantGrowthRate2D M δ k ≤ 0
theorem isCriticalBifurcationWavenumber_def (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k_c : ℝ) :
    IsCriticalBifurcationWavenumber M δ k_c =
      (0 ≤ k_c ∧ dominantGrowthRate2D M δ k_c = 0 ∧
        ∀ k ≥ 0, dominantGrowthRate2D M δ k ≤ 0) := rfl
@[simp, grind =] theorem isCriticalBifurcationWavenumber_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    {δ k_c : ℝ} : IsCriticalBifurcationWavenumber M δ k_c ↔
      0 ≤ k_c ∧ dominantGrowthRate2D M δ k_c = 0 ∧
        ∀ k ≥ 0, dominantGrowthRate2D M δ k ≤ 0 := Iff.rfl

/-- Under neutral stability, `k_c ≥ 0` is a critical bifurcation wavenumber iff at least one
dispersion branch has zero real part at `k_c`. -/
theorem isCriticalBifurcationWavenumber_iff_re_eq_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k_c : ℝ) :
    IsCriticalBifurcationWavenumber M δ k_c ↔
      0 ≤ k_c ∧ ((dispersionEigenvaluePlus M δ k_c).re = 0 ∨
        (dispersionEigenvalueMinus M δ k_c).re = 0) ∧
        ∀ k ≥ 0, dominantGrowthRate2D M δ k ≤ 0 := by
  rw [isCriticalBifurcationWavenumber_iff, dominantGrowthRate2D_def]
  refine ⟨fun ⟨hk, h0, hle⟩ ↦ ⟨hk, Or.inl h0, hle⟩, fun ⟨hk, hor, hle⟩ ↦ ⟨hk, ?_, hle⟩⟩
  rcases hor with h0 | h0
  · exact h0
  · exact le_antisymm (hle k_c hk)
      (h0 ▸ dispersionEigenvalueMinus_re_le_dominantGrowthRate2D M δ k_c)

private lemma dominantGrowthRate2D_nonpos_iff_beta_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    {δ k : ℝ} (hα : TauCeti.PDE.dispersionAlpha M δ (k ^ 2) < 0) :
    dominantGrowthRate2D M δ k ≤ 0 ↔ 0 ≤ TauCeti.PDE.dispersionBeta M δ (k ^ 2) := by
  rw [dominantGrowthRate2D_eq, TauCeti.PDE.dispersionDisc_def]
  set α := TauCeti.PDE.dispersionAlpha M δ (k ^ 2); set β := TauCeti.PDE.dispersionBeta M δ (k ^ 2)
  refine ⟨fun hle ↦ ?_, fun hβ ↦ ?_⟩
  · by_contra hβ_neg; push Not at hβ_neg
    have hdisc_pos : 0 < α ^ 2 - 4 * β := by nlinarith [sq_nonneg α]
    rw [max_eq_left hdisc_pos.le] at hle
    linarith [((abs_of_neg hα).symm.trans (Real.sqrt_sq_eq_abs α).symm).trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg α) (by linarith : α ^ 2 < α ^ 2 - 4 * β))]
  · have hsqrt : Real.sqrt (max (α ^ 2 - 4 * β) 0) ≤ -α :=
      (Real.sqrt_le_sqrt (max_le (by linarith) (sq_nonneg α))).trans_eq
        ((Real.sqrt_sq_eq_abs α).trans (abs_of_neg hα))
    linarith

private lemma dominantGrowthRate2D_eq_zero_iff_beta_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    {δ k : ℝ} (hα : TauCeti.PDE.dispersionAlpha M δ (k ^ 2) < 0) :
    dominantGrowthRate2D M δ k = 0 ↔ TauCeti.PDE.dispersionBeta M δ (k ^ 2) = 0 := by
  rw [dominantGrowthRate2D_eq, TauCeti.PDE.dispersionDisc_def]
  set α := TauCeti.PDE.dispersionAlpha M δ (k ^ 2); set β := TauCeti.PDE.dispersionBeta M δ (k ^ 2)
  refine ⟨fun h0 ↦ ?_, fun hβ ↦ ?_⟩
  · have hsqrt_eq : Real.sqrt (max (α ^ 2 - 4 * β) 0) = -α := by linarith
    have hmax_pos : 0 < max (α ^ 2 - 4 * β) 0 := by
      by_contra hnp; push Not at hnp; rw [Real.sqrt_eq_zero_of_nonpos hnp] at hsqrt_eq; linarith
    have hdisc_pos : 0 < α ^ 2 - 4 * β := by
      by_contra hnp; push Not at hnp; rw [max_eq_right hnp] at hmax_pos; exact lt_irrefl 0 hmax_pos
    rw [max_eq_left hdisc_pos.le] at hsqrt_eq
    have hsq : Real.sqrt (α ^ 2 - 4 * β) ^ 2 = (-α) ^ 2 := congrArg (· ^ 2) hsqrt_eq
    rw [Real.sq_sqrt hdisc_pos.le] at hsq; linarith
  · rw [hβ, mul_zero, sub_zero, max_eq_left (sq_nonneg α), Real.sqrt_sq_eq_abs, abs_of_neg hα]; ring

private lemma dispersionAlpha_zero_sq (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) :
    TauCeti.PDE.dispersionAlpha M δ (0 ^ 2) = M.trace := by
  rw [TauCeti.PDE.dispersionAlpha_def]; ring
private lemma dispersionDisc_zero_sq (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) :
    TauCeti.PDE.dispersionDisc M δ (0 ^ 2) = M.trace ^ 2 - 4 * M.det := by
  rw [TauCeti.PDE.dispersionDisc_def, TauCeti.PDE.dispersionAlpha_def,
    TauCeti.PDE.dispersionBeta_def]; ring

/-- At `k = 0`, `dominantGrowthRate2D M δ 0 = 0` holds iff `(M.det = 0 ∧ M.trace ≤ 0)`
(stationary criticality) or `(M.trace = 0 ∧ 0 < M.det)` (Hopf criticality). -/
theorem dominantGrowthRate2D_zero_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) :
    dominantGrowthRate2D M δ 0 = 0 ↔
      (M.det = 0 ∧ M.trace ≤ 0) ∨ (M.trace = 0 ∧ 0 < M.det) := by
  rw [dominantGrowthRate2D_eq, dispersionAlpha_zero_sq, dispersionDisc_zero_sq]
  refine ⟨fun h0 ↦ ?_, fun hor ↦ ?_⟩
  · have htr_le : M.trace ≤ 0 := by linarith [Real.sqrt_nonneg (max (M.trace ^ 2 - 4 * M.det) 0)]
    have hsqrt : Real.sqrt (max (M.trace ^ 2 - 4 * M.det) 0) = -M.trace := by linarith
    rcases le_or_gt 0 (M.trace ^ 2 - 4 * M.det) with hdisc | hdisc
    · rw [max_eq_left hdisc] at hsqrt
      have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = (-M.trace) ^ 2 :=
        congrArg (· ^ 2) hsqrt
      rw [Real.sq_sqrt hdisc] at hsq; exact Or.inl ⟨by linarith, htr_le⟩
    · rw [max_eq_right hdisc.le, Real.sqrt_zero] at hsqrt
      have htr0 : M.trace = 0 := by linarith
      exact Or.inr ⟨htr0, by rw [htr0] at hdisc; nlinarith⟩
  · rcases hor with ⟨hdet0, htr_le⟩ | ⟨htr0, hdet_pos⟩
    · rw [hdet0, mul_zero, sub_zero, max_eq_left (sq_nonneg M.trace),
        Real.sqrt_sq_eq_abs, abs_of_nonpos htr_le]; ring
    · rw [htr0, max_eq_right (by nlinarith), Real.sqrt_zero]; ring

/-- Any stationary homogeneous critical bifurcation (`k_c = 0`, real eigenvalue) satisfies
`M.det = 0 ∧ M.trace ≤ 0`. -/
theorem isCriticalBifurcationWavenumber_zero_of_im_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    {δ : ℝ} (hc : IsCriticalBifurcationWavenumber M δ 0)
    (him : (dispersionEigenvaluePlus M δ 0).im = 0) : M.det = 0 ∧ M.trace ≤ 0 := by
  rcases (dominantGrowthRate2D_zero_eq_zero_iff M δ).mp hc.2.1 with hst | ⟨htr0, hdet_pos⟩
  · exact hst
  · exfalso; rw [dispersionEigenvaluePlus_im, dispersionDisc_zero_sq, htr0] at him
    have hpos : 0 < max (-(0 ^ 2 - 4 * M.det)) 0 :=
      (by linarith : 0 < -(0 ^ 2 - 4 * M.det)).trans_le (le_max_left _ _)
    linarith [div_pos (Real.sqrt_pos.mpr hpos) (by norm_num : (0 : ℝ) < 2)]

/-- Stationary homogeneous critical bifurcation (`k_c = 0`, real principal eigenvalue, `0 < δ`)
occurs iff `M.det = 0 ∧ M.trace ≤ 0 ∧ δ * M 0 0 + M 1 1 ≤ 0`. -/
theorem isCriticalBifurcationWavenumber_zero_stationary_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    {δ : ℝ} (hδ : 0 < δ) :
    (IsCriticalBifurcationWavenumber M δ 0 ∧ (dispersionEigenvaluePlus M δ 0).im = 0) ↔
      M.det = 0 ∧ M.trace ≤ 0 ∧ δ * M 0 0 + M 1 1 ≤ 0 := by
  refine ⟨fun ⟨hc, him⟩ ↦ ?_, fun ⟨hdet0, htr_le, hlin_le⟩ ↦ ?_⟩
  · obtain ⟨hdet0, htr_le⟩ := isCriticalBifurcationWavenumber_zero_of_im_eq_zero hc him
    refine ⟨hdet0, htr_le, ?_⟩
    by_contra hpos; push Not at hpos
    let k₁ : ℝ := Real.sqrt ((δ * M 0 0 + M 1 1) / (2 * δ))
    have hk₁_pos : 0 < k₁ := Real.sqrt_pos.mpr (div_pos hpos (by positivity))
    have hα₁ : TauCeti.PDE.dispersionAlpha M δ (k₁ ^ 2) < 0 := by
      rw [TauCeti.PDE.dispersionAlpha_def]; nlinarith [sq_pos_of_pos hk₁_pos]
    have hβ₁ := (dominantGrowthRate2D_nonpos_iff_beta_nonneg hα₁).mp (hc.2.2 k₁ hk₁_pos.le)
    rw [Real.sq_sqrt (div_pos hpos (by positivity)).le, TauCeti.PDE.dispersionBeta_at_min hδ,
      hdet0, zero_sub] at hβ₁
    linarith [div_pos (sq_pos_of_pos hpos) (by positivity : 0 < 4 * δ)]
  · refine ⟨⟨le_rfl, (dominantGrowthRate2D_zero_eq_zero_iff M δ).mpr (Or.inl ⟨hdet0, htr_le⟩),
      fun k hk ↦ ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le hk with rfl | hk_pos
      · exact ((dominantGrowthRate2D_zero_eq_zero_iff M δ).mpr (Or.inl ⟨hdet0, htr_le⟩)).le
      · have hα : TauCeti.PDE.dispersionAlpha M δ (k ^ 2) < 0 := by
          rw [TauCeti.PDE.dispersionAlpha_def]; nlinarith [sq_pos_of_pos hk_pos]
        rw [dominantGrowthRate2D_nonpos_iff_beta_nonneg hα, TauCeti.PDE.dispersionBeta_def, hdet0]
        nlinarith [sq_nonneg k, sq_nonneg (k ^ 2)]
    · rw [dispersionEigenvaluePlus_im, dispersionDisc_zero_sq, hdet0, mul_zero, sub_zero,
        max_eq_right (neg_nonpos.mpr (sq_nonneg M.trace)), Real.sqrt_zero, zero_div]

/-- **Heterogeneous Turing Critical Wavenumber Classification**: for `0 < δ` and `M.trace < 0`,
`0 < k_c` is a critical destabilizing wavenumber iff `0 < δ * M 0 0 + M 1 1`,
`(δ * M 0 0 - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0`, and `k_c = √((δ * M 0 0 + M 1 1) / (2 * δ))`. -/
theorem isCriticalBifurcationWavenumber_pos_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k_c : ℝ}
    (hδ : 0 < δ) (htr : M.trace < 0) :
    (0 < k_c ∧ IsCriticalBifurcationWavenumber M δ k_c) ↔
      0 < δ * M 0 0 + M 1 1 ∧ (δ * M 0 0 - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0 ∧
        k_c = Real.sqrt ((δ * M 0 0 + M 1 1) / (2 * δ)) := by
  have hα_neg : ∀ k : ℝ, TauCeti.PDE.dispersionAlpha M δ (k ^ 2) < 0 := fun k ↦ by
    rw [TauCeti.PDE.dispersionAlpha_def]; nlinarith [sq_nonneg k]
  have hdet_id : (δ * M 0 0 + M 1 1) ^ 2 - 4 * δ * M.det =
      (δ * M 0 0 - M 1 1) ^ 2 + 4 * δ * M 0 1 * M 1 0 := by rw [Matrix.det_fin_two]; ring
  refine ⟨fun ⟨hk_pos, _, h0, hle⟩ ↦ ?_, fun ⟨hlin_pos, htang, hk_eq⟩ ↦ ?_⟩
  · have hβ_c := (dominantGrowthRate2D_eq_zero_iff_beta_eq_zero (hα_neg k_c)).mp h0
    have hβ_nn : ∀ k ≥ 0, 0 ≤ TauCeti.PDE.dispersionBeta M δ (k ^ 2) := fun k hk ↦
      (dominantGrowthRate2D_nonpos_iff_beta_nonneg (hα_neg k)).mp (hle k hk)
    have hdet_nn : 0 ≤ M.det := by simpa [TauCeti.PDE.dispersionBeta_def] using hβ_nn 0 le_rfl
    have hlin_pos : 0 < δ * M 0 0 + M 1 1 := by
      have hmul : (δ * M 0 0 + M 1 1) * k_c ^ 2 = δ * (k_c ^ 2) ^ 2 + M.det := by
        rw [TauCeti.PDE.dispersionBeta_def] at hβ_c; linarith
      exact pos_of_mul_pos_left (by rw [hmul]; positivity) (sq_nonneg k_c)
    let κ_min : ℝ := (δ * M 0 0 + M 1 1) / (2 * δ)
    have hκ_pos : 0 < κ_min := div_pos hlin_pos (by positivity)
    have hmin_nn : 0 ≤ TauCeti.PDE.dispersionBeta M δ κ_min := by
      simpa only [Real.sq_sqrt hκ_pos.le] using hβ_nn (Real.sqrt κ_min) (Real.sqrt_nonneg _)
    have hmin_zero : TauCeti.PDE.dispersionBeta M δ κ_min = 0 :=
      le_antisymm (hβ_c ▸ TauCeti.PDE.dispersionBeta_ge_min hδ (k_c ^ 2)) hmin_nn
    have hsq_vertex : δ * (k_c ^ 2 - κ_min) ^ 2 = 0 := by
      calc δ * (k_c ^ 2 - κ_min) ^ 2
          = TauCeti.PDE.dispersionBeta M δ (k_c ^ 2) - TauCeti.PDE.dispersionBeta M δ κ_min := by
            rw [TauCeti.PDE.dispersionBeta_def, TauCeti.PDE.dispersionBeta_at_min hδ]
            dsimp [κ_min]; field_simp [hδ.ne']; ring
        _ = 0 := by rw [hβ_c, hmin_zero, sub_self]
    have hk_sq : k_c ^ 2 = κ_min :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq_vertex).resolve_left hδ.ne'))
    rw [TauCeti.PDE.dispersionBeta_at_min hδ, sub_eq_zero,
      eq_div_iff (by positivity : (4 * δ) ≠ 0)] at hmin_zero
    refine ⟨hlin_pos, by linarith [hdet_id, hmin_zero], ?_⟩
    change k_c = Real.sqrt κ_min; rw [← hk_sq, Real.sqrt_sq hk_pos.le]
  · let κ_min : ℝ := (δ * M 0 0 + M 1 1) / (2 * δ)
    have hκ_pos : 0 < κ_min := div_pos hlin_pos (by positivity)
    have hk_pos : 0 < k_c := hk_eq ▸ Real.sqrt_pos.mpr hκ_pos
    have hmin_zero : TauCeti.PDE.dispersionBeta M δ κ_min = 0 := by
      rw [TauCeti.PDE.dispersionBeta_at_min hδ, sub_eq_zero,
        eq_div_iff (by positivity : (4 * δ) ≠ 0)]; linarith [hdet_id, htang]
    have hk_sq : k_c ^ 2 = κ_min := by rw [hk_eq, Real.sq_sqrt hκ_pos.le]
    exact ⟨hk_pos, hk_pos.le,
      (dominantGrowthRate2D_eq_zero_iff_beta_eq_zero (hα_neg k_c)).mpr (hk_sq ▸ hmin_zero),
      fun k _ ↦ (dominantGrowthRate2D_nonpos_iff_beta_nonneg (hα_neg k)).mpr
        (hmin_zero ▸ TauCeti.PDE.dispersionBeta_ge_min hδ (k ^ 2))⟩

/-- At any heterogeneous critical Turing wavenumber (`0 < δ`, `M.trace < 0`, `0 < k_c`), the
homogeneous equilibrium satisfies `0 < M.det` and `(dispersionEigenvaluePlus M δ k_c).im = 0`. -/
theorem isCriticalBifurcationWavenumber_pos_det_pos_and_im_eq_zero
    {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k_c : ℝ} (hδ : 0 < δ) (htr : M.trace < 0)
    (hk_pos : 0 < k_c) (hc : IsCriticalBifurcationWavenumber M δ k_c) :
    0 < M.det ∧ (dispersionEigenvaluePlus M δ k_c).im = 0 := by
  obtain ⟨hlin_pos, htang, _⟩ := (isCriticalBifurcationWavenumber_pos_iff hδ htr).mp ⟨hk_pos, hc⟩
  have h4det : 4 * δ * M.det = (δ * M 0 0 + M 1 1) ^ 2 := by
    rw [Matrix.det_fin_two]; linear_combination -htang
  have hdet_pos : 0 < M.det :=
    pos_of_mul_pos_right (by nlinarith [sq_pos_of_pos hlin_pos] : 0 < 4 * δ * M.det) (by positivity)
  have hα_neg : TauCeti.PDE.dispersionAlpha M δ (k_c ^ 2) < 0 := by
    rw [TauCeti.PDE.dispersionAlpha_def]; nlinarith [sq_nonneg k_c]
  have hβ0 := (dominantGrowthRate2D_eq_zero_iff_beta_eq_zero hα_neg).mp hc.2.1
  have hdisc_nn : 0 ≤ TauCeti.PDE.dispersionDisc M δ (k_c ^ 2) := by
    rw [TauCeti.PDE.dispersionDisc_def, hβ0]
    nlinarith [sq_nonneg (TauCeti.PDE.dispersionAlpha M δ (k_c ^ 2))]
  rw [dispersionEigenvaluePlus_im, max_eq_right (neg_nonpos.mpr hdisc_nn), Real.sqrt_zero, zero_div]
  exact ⟨hdet_pos, rfl⟩

/-! ### 4. Dominant Perturbation Wavenumber Existence and Main Dichotomy Theorem -/

/-- A wavenumber `k_star` is a **dominant perturbation wavenumber** for `(M, δ)` if `0 ≤ k_star`
and `dominantGrowthRate2D M δ k ≤ dominantGrowthRate2D M δ k_star` for all `k ≥ 0`. -/
def IsDominantWavenumber2D (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k_star : ℝ) : Prop :=
  0 ≤ k_star ∧ ∀ k ≥ 0, dominantGrowthRate2D M δ k ≤ dominantGrowthRate2D M δ k_star
theorem isDominantWavenumber2D_def (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k_star : ℝ) :
    IsDominantWavenumber2D M δ k_star =
      (0 ≤ k_star ∧ ∀ k ≥ 0, dominantGrowthRate2D M δ k ≤ dominantGrowthRate2D M δ k_star) := rfl
@[simp, grind =] theorem isDominantWavenumber2D_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k_star : ℝ} :
    IsDominantWavenumber2D M δ k_star ↔
      0 ≤ k_star ∧ ∀ k ≥ 0, dominantGrowthRate2D M δ k ≤ dominantGrowthRate2D M δ k_star := Iff.rfl

/-- By evenness of `dominantGrowthRate2D`, a dominant wavenumber maximizes `dominantGrowthRate2D`
over all `k : ℝ`. -/
theorem IsDominantWavenumber2D.le_all {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k_star : ℝ}
    (hk : IsDominantWavenumber2D M δ k_star) (k : ℝ) :
    dominantGrowthRate2D M δ k ≤ dominantGrowthRate2D M δ k_star := by
  rw [← dominantGrowthRate2D_abs M δ k]; exact hk.2 |k| (abs_nonneg k)

private lemma dispersionDisc_eq_sq_add_offDiag (M : Matrix (Fin 2) (Fin 2) ℝ) (δ K : ℝ) :
    TauCeti.PDE.dispersionDisc M δ K =
      ((M 0 0 - M 1 1) - (1 - δ) * K) ^ 2 + 4 * M 0 1 * M 1 0 := by
  rw [TauCeti.PDE.dispersionDisc_def, TauCeti.PDE.dispersionAlpha_def,
    TauCeti.PDE.dispersionBeta_def, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

private lemma half_add_abs_sub_eq_max (p q : ℝ) : (p + q + |p - q|) / 2 = max p q := by
  rcases le_total p q with hpq | hqp <;>
    [rw [abs_of_nonpos (sub_nonpos.mpr hpq), max_eq_right hpq];
     rw [abs_of_nonneg (sub_nonneg.mpr hqp), max_eq_left hqp]] <;> ring

/-- Global quadratic upper bound on `dominantGrowthRate2D M δ k` across all `δ, k : ℝ`. -/
theorem dominantGrowthRate2D_le_quadratic_upper (M : Matrix (Fin 2) (Fin 2) ℝ) (δ k : ℝ) :
    dominantGrowthRate2D M δ k ≤
      max (M 0 0) (M 1 1) + Real.sqrt (max (4 * M 0 1 * M 1 0) 0) / 2 - min 1 δ * k ^ 2 := by
  let p := M 0 0 - k ^ 2; let q := M 1 1 - δ * k ^ 2
  let s := Real.sqrt (max (4 * M 0 1 * M 1 0) 0)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = max (4 * M 0 1 * M 1 0) 0 := Real.sq_sqrt (le_max_right _ _)
  have hdisc_le : max (TauCeti.PDE.dispersionDisc M δ (k ^ 2)) 0 ≤ (|p - q| + s) ^ 2 := by
    rw [dispersionDisc_eq_sq_add_offDiag,
      show (M 0 0 - M 1 1) - (1 - δ) * k ^ 2 = p - q by dsimp [p, q]; ring]
    refine max_le ?_ (sq_nonneg _)
    have hoff : 4 * M 0 1 * M 1 0 ≤ s ^ 2 := hs_sq ▸ le_max_left _ _
    nlinarith [sq_abs (p - q), abs_nonneg (p - q), hs_nn]
  have hsqrt_le : Real.sqrt (max (TauCeti.PDE.dispersionDisc M δ (k ^ 2)) 0) ≤ |p - q| + s :=
    (Real.sqrt_le_sqrt hdisc_le).trans_eq (Real.sqrt_sq (by positivity))
  have hα_eq : TauCeti.PDE.dispersionAlpha M δ (k ^ 2) = p + q := by
    rw [TauCeti.PDE.dispersionAlpha_def, Matrix.trace_fin_two]; dsimp [p, q]; ring
  have hstep1 : dominantGrowthRate2D M δ k ≤ max p q + s / 2 := by
    rw [dominantGrowthRate2D_eq, hα_eq, ← half_add_abs_sub_eq_max p q]; linarith
  have hp_le : p ≤ max (M 0 0) (M 1 1) - min 1 δ * k ^ 2 := by
    dsimp [p]; nlinarith [min_le_left 1 δ, le_max_left (M 0 0) (M 1 1), sq_nonneg k]
  have hq_le : q ≤ max (M 0 0) (M 1 1) - min 1 δ * k ^ 2 := by
    dsimp [q]; nlinarith [min_le_right 1 δ, le_max_right (M 0 0) (M 1 1), sq_nonneg k]
  linarith [max_le hp_le hq_le]

/-- **Coercive High-Wavenumber Decay**: for `0 < δ`, `dominantGrowthRate2D M δ k → -∞` as
`k → +∞`. -/
theorem tendsto_dominantGrowthRate2D_atTop_atBot (M : Matrix (Fin 2) (Fin 2) ℝ) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (dominantGrowthRate2D M δ) atTop atBot := by
  let B := max (M 0 0) (M 1 1) + Real.sqrt (max (4 * M 0 1 * M 1 0) 0) / 2
  have hsq : Tendsto (fun k : ℝ ↦ min 1 δ * k ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (lt_min zero_lt_one hδ)
  have hquad : Tendsto (fun k : ℝ ↦ B - min 1 δ * k ^ 2) atTop atBot := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hsq)
  exact tendsto_atBot_mono (dominantGrowthRate2D_le_quadratic_upper M δ) hquad

/-- **Existence of Dominant Perturbation Wavenumber**: for every `M : Matrix (Fin 2) (Fin 2) ℝ` and
`0 < δ`, there exists `k_star ≥ 0` maximizing `dominantGrowthRate2D M δ` on `[0, ∞)`. -/
theorem exists_isDominantWavenumber2D (M : Matrix (Fin 2) (Fin 2) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k_star : ℝ, IsDominantWavenumber2D M δ k_star := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_atBot.mp (tendsto_dominantGrowthRate2D_atTop_atBot M hδ))
      (dominantGrowthRate2D M δ 0 - 1))
  let R := max R₀ 0
  obtain ⟨k_star, hk_mem, hk_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, le_max_right R₀ 0⟩ (continuous_dominantGrowthRate2D M δ).continuousOn
  have hk_max' := isMaxOn_iff.mp hk_max
  refine ⟨k_star, hk_mem.1, fun k hk ↦ ?_⟩
  rcases le_or_gt k R with hkR | hkR
  · exact hk_max' k ⟨hk, hkR⟩
  · linarith [hk_max' 0 ⟨le_rfl, le_max_right R₀ 0⟩, hR₀ k ((le_max_left R₀ 0).trans hkR.le)]

/-- **Main Dominant Wavenumber Dichotomy Theorem**: for any `M : Matrix (Fin 2) (Fin 2) ℝ`, `0 < δ`,
and `IsDominantWavenumber2D M δ k_star`, either `k_star = 0` (homogeneous / tipping regime), or
`0 < k_star` with `(dispersionEigenvaluePlus M δ k_star).im = 0` and
`k_star ^ 2 = (M 0 0 * δ + M 1 1) / (2 * δ) - (1 + δ) / (2 * δ) * dominantGrowthRate2D M δ k_star`
(heterogeneous / Turing regime). -/
theorem dominant_wavenumber_eq_zero_or_sq_eq {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k_star : ℝ}
    (hδ : 0 < δ) (hk : IsDominantWavenumber2D M δ k_star) :
    k_star = 0 ∨ (0 < k_star ∧ (dispersionEigenvaluePlus M δ k_star).im = 0 ∧
      k_star ^ 2 = (M 0 0 * δ + M 1 1) / (2 * δ) -
        (1 + δ) / (2 * δ) * dominantGrowthRate2D M δ k_star) := by
  rcases eq_or_lt_of_le hk.1 with rfl | hk_pos
  · exact Or.inl rfl
  · right
    let u : ℝ → ℝ := fun K ↦ TauCeti.PDE.dispersionDisc M δ K
    have hu_cont : Continuous (fun k : ℝ ↦ u (k ^ 2)) := by
      have heq : (fun k : ℝ ↦ u (k ^ 2)) =
          fun k : ℝ ↦ ((M 0 0 - M 1 1) - (1 - δ) * k ^ 2) ^ 2 + 4 * M 0 1 * M 1 0 :=
        funext fun k ↦ dispersionDisc_eq_sq_add_offDiag M δ (k ^ 2)
      rw [heq]; fun_prop
    have hu_nonneg : 0 ≤ u (k_star ^ 2) := by
      by_contra hu_neg; push Not at hu_neg
      obtain ⟨r, hr_pos, hr_ball⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_lt hu_cont continuous_const).mem_nhds hu_neg)
      let k₁ := max (k_star / 2) (k_star - r / 2)
      have hk₁_pos : 0 < k₁ := (half_pos hk_pos).trans_le (le_max_left _ _)
      have hk₁_lt : k₁ < k_star := max_lt (half_lt_self hk_pos) (by linarith)
      have hu₁_neg : u (k₁ ^ 2) < 0 := hr_ball <| by
        rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hk₁_lt)]
        linarith [le_max_right (k_star / 2) (k_star - r / 2)]
      have hg₁ : dominantGrowthRate2D M δ k₁ = (M.trace - k₁ ^ 2 * (1 + δ)) / 2 := by
        rw [dominantGrowthRate2D_eq, max_eq_right hu₁_neg.le, Real.sqrt_zero, add_zero,
          TauCeti.PDE.dispersionAlpha_def]
      have hg_star : dominantGrowthRate2D M δ k_star = (M.trace - k_star ^ 2 * (1 + δ)) / 2 := by
        rw [dominantGrowthRate2D_eq, max_eq_right hu_neg.le, Real.sqrt_zero, add_zero,
          TauCeti.PDE.dispersionAlpha_def]
      have hsq_lt : k₁ ^ 2 < k_star ^ 2 := pow_lt_pow_left₀ hk₁_lt hk₁_pos.le two_ne_zero
      linarith [hk.2 k₁ hk₁_pos.le, show dominantGrowthRate2D M δ k_star <
        dominantGrowthRate2D M δ k₁ by rw [hg₁, hg_star]; nlinarith]
    have hu_pos : 0 < u (k_star ^ 2) := by
      rcases eq_or_lt_of_le hu_nonneg with hu_zero | hu_pos
      · exfalso
        have hu_zero' : ((M 0 0 - M 1 1) - (1 - δ) * k_star ^ 2) ^ 2 + 4 * M 0 1 * M 1 0 = 0 :=
          (dispersionDisc_eq_sq_add_offDiag M δ (k_star ^ 2)).symm.trans hu_zero.symm
        rcases lt_trichotomy (M 0 1 * M 1 0) 0 with hoff_neg | hoff_zero | hoff_pos
        · by_cases hδ1 : δ = 1
          · have hu_all : ∀ k : ℝ, u (k ^ 2) = 0 := fun k ↦ by
              rw [show u (k ^ 2) = ((M 0 0 - M 1 1) - (1 - δ) * k ^ 2) ^ 2 + 4 * M 0 1 * M 1 0 from
                dispersionDisc_eq_sq_add_offDiag M δ (k ^ 2)]
              rw [hδ1, sub_self, zero_mul] at hu_zero' ⊢; exact hu_zero'
            have hg0 : dominantGrowthRate2D M δ 0 = M.trace / 2 := by
              rw [dominantGrowthRate2D_eq, show TauCeti.PDE.dispersionDisc M δ (0 ^ 2) = u (0 ^ 2)
                from rfl, hu_all 0, max_self, Real.sqrt_zero, add_zero,
                TauCeti.PDE.dispersionAlpha_def]; ring
            have hgs : dominantGrowthRate2D M δ k_star = (M.trace - k_star ^ 2 * (1 + δ)) / 2 := by
              rw [dominantGrowthRate2D_eq,
                show TauCeti.PDE.dispersionDisc M δ (k_star ^ 2) = u (k_star ^ 2) from rfl,
                ← hu_zero, max_self, Real.sqrt_zero, add_zero, TauCeti.PDE.dispersionAlpha_def]
            have hle0 := hk.2 0 le_rfl; rw [hg0, hgs] at hle0; nlinarith [sq_pos_of_pos hk_pos]
          · let K₀ := k_star ^ 2; have hK₀_pos : 0 < K₀ := sq_pos_of_pos hk_pos
            let s := (M 0 0 - M 1 1) - (1 - δ) * K₀
            have hs_ne : s ≠ 0 := fun hs0 ↦ by dsimp [s, K₀] at hs0; rw [hs0] at hu_zero'; nlinarith
            let c := -2 * (1 - δ) * s
            have hc_abs_pos : 0 < |c| := abs_pos.mpr <|
              mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hδ1))) hs_ne
            let σ : ℝ := if 0 < c then 1 else -1
            have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
            have hσ_le : σ ≤ 1 := by dsimp [σ]; split_ifs <;> norm_num
            have hσ_ge : -1 ≤ σ := by dsimp [σ]; split_ifs <;> norm_num
            have hcσ : c * σ = |c| := by
              dsimp [σ]; split_ifs with hc_pos
              · rw [mul_one, abs_of_pos hc_pos]
              · push Not at hc_pos; rw [mul_neg_one, abs_of_nonpos hc_pos]
            let ε := min (K₀ / 2) (|c| / (2 * (1 + δ) ^ 2))
            have hε_pos : 0 < ε := lt_min (half_pos hK₀_pos) (div_pos hc_abs_pos (by positivity))
            have hε_k0 : ε ≤ K₀ / 2 := min_le_left _ _
            have hε_c : ε ≤ |c| / (2 * (1 + δ) ^ 2) := min_le_right _ _
            let K := K₀ + σ * ε; have hK_pos : 0 < K := by dsimp [K]; nlinarith
            have huK : |c| * ε ≤ u K := by
              have hexp : u K = c * σ * ε + (1 - δ) ^ 2 * σ ^ 2 * ε ^ 2 := by
                change TauCeti.PDE.dispersionDisc M δ K = _
                rw [dispersionDisc_eq_sq_add_offDiag]; dsimp [K, c, s, K₀]
                linear_combination hu_zero'
              rw [hexp, hcσ, hσ_sq, mul_one]; nlinarith [sq_nonneg ((1 - δ) * ε)]
            let k₁ := Real.sqrt K; have hk₁_sq : k₁ ^ 2 = K := Real.sq_sqrt hK_pos.le
            have huK_pos : 0 < u K := (mul_pos hc_abs_pos hε_pos).trans_le huK
            have hK_lin : K * (1 + δ) ≤ K₀ * (1 + δ) + (1 + δ) * ε := by
              calc K * (1 + δ) = K₀ * (1 + δ) + σ * (ε * (1 + δ)) := by dsimp [K]; ring
                _ ≤ K₀ * (1 + δ) + 1 * (ε * (1 + δ)) := by gcongr
                _ = K₀ * (1 + δ) + (1 + δ) * ε := by ring
            have hsqrt_ge : Real.sqrt (|c| * ε) ≤ Real.sqrt (u K) := Real.sqrt_le_sqrt huK
            have hg₁_ge : (M.trace - K₀ * (1 + δ) - (1 + δ) * ε + Real.sqrt (|c| * ε)) / 2 ≤
                dominantGrowthRate2D M δ k₁ := by
              rw [dominantGrowthRate2D_eq, hk₁_sq,
                show TauCeti.PDE.dispersionDisc M δ K = u K from rfl,
                max_eq_left huK_pos.le, TauCeti.PDE.dispersionAlpha_def]; linarith
            have hgs_eq : dominantGrowthRate2D M δ k_star = (M.trace - K₀ * (1 + δ)) / 2 := by
              rw [dominantGrowthRate2D_eq,
                show TauCeti.PDE.dispersionDisc M δ (k_star ^ 2) = u (k_star ^ 2) from rfl,
                ← hu_zero, max_self, Real.sqrt_zero, add_zero, TauCeti.PDE.dispersionAlpha_def]
            have hsq_strict : ((1 + δ) * ε) ^ 2 < |c| * ε := by
              have hbound := (le_div_iff₀ (by positivity : 0 < 2 * (1 + δ) ^ 2)).mp hε_c
              nlinarith [show 0 < (1 + δ) ^ 2 * ε ^ 2 by positivity]
            have hgt_eps : (1 + δ) * ε < Real.sqrt (|c| * ε) :=
              (Real.sqrt_sq (by positivity : 0 ≤ (1 + δ) * ε)).symm.trans_lt
                (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_strict)
            linarith [hk.2 k₁ (Real.sqrt_nonneg K), hg₁_ge, hgs_eq]
        · have hmax_formula : ∀ k : ℝ,
              dominantGrowthRate2D M δ k = max (M 0 0 - k ^ 2) (M 1 1 - δ * k ^ 2) := fun k ↦ by
            let p := M 0 0 - k ^ 2; let q := M 1 1 - δ * k ^ 2
            have hdisc : TauCeti.PDE.dispersionDisc M δ (k ^ 2) = (p - q) ^ 2 := by
              rw [dispersionDisc_eq_sq_add_offDiag]; dsimp [p, q]; linear_combination 4 * hoff_zero
            have hα : TauCeti.PDE.dispersionAlpha M δ (k ^ 2) = p + q := by
              rw [TauCeti.PDE.dispersionAlpha_def, Matrix.trace_fin_two]; dsimp [p, q]; ring
            rw [dominantGrowthRate2D_eq, hdisc, max_eq_left (sq_nonneg _), Real.sqrt_sq_eq_abs, hα,
              half_add_abs_sub_eq_max]
          have hle0 := hk.2 0 le_rfl; rw [hmax_formula 0, hmax_formula k_star] at hle0
          linarith [max_lt
            (by linarith [le_max_left (M 0 0 - 0 ^ 2) (M 1 1 - δ * 0 ^ 2), sq_pos_of_pos hk_pos] :
              M 0 0 - k_star ^ 2 < max (M 0 0 - 0 ^ 2) (M 1 1 - δ * 0 ^ 2))
            (by linarith [le_max_right (M 0 0 - 0 ^ 2) (M 1 1 - δ * 0 ^ 2),
                mul_pos hδ (sq_pos_of_pos hk_pos)] :
              M 1 1 - δ * k_star ^ 2 < max (M 0 0 - 0 ^ 2) (M 1 1 - δ * 0 ^ 2))]
        · nlinarith [sq_nonneg ((M 0 0 - M 1 1) - (1 - δ) * k_star ^ 2)]
      · exact hu_pos
    have him_zero : (dispersionEigenvaluePlus M δ k_star).im = 0 := by
      rw [dispersionEigenvaluePlus_im,
        show TauCeti.PDE.dispersionDisc M δ (k_star ^ 2) = u (k_star ^ 2) from rfl,
        max_eq_right (by linarith), Real.sqrt_zero, zero_div]
    have hnhds_pos : {k : ℝ | 0 < u (k ^ 2)} ∈ 𝓝 k_star :=
      (isOpen_lt continuous_const hu_cont).mem_nhds hu_pos
    have hev_eq : dominantGrowthRate2D M δ =ᶠ[𝓝 k_star]
        fun k ↦ (TauCeti.PDE.dispersionAlpha M δ (k ^ 2) + Real.sqrt (u (k ^ 2))) / 2 := by
      filter_upwards [hnhds_pos] with k hk_u
      rw [dominantGrowthRate2D_eq, show TauCeti.PDE.dispersionDisc M δ (k ^ 2) = u (k ^ 2) from rfl,
        max_eq_left hk_u.le]
    have hu_diff : DifferentiableAt ℝ (fun k : ℝ ↦ u (k ^ 2)) k_star := by
      rw [funext fun k ↦ dispersionDisc_eq_sq_add_offDiag M δ (k ^ 2)]; fun_prop
    have hα_diff : DifferentiableAt ℝ (fun k : ℝ ↦ TauCeti.PDE.dispersionAlpha M δ (k ^ 2))
        k_star := by
      rw [funext fun k ↦ TauCeti.PDE.dispersionAlpha_def M δ (k ^ 2)]; fun_prop
    have hdom_diff : DifferentiableAt ℝ (dominantGrowthRate2D M δ) k_star :=
      ((hα_diff.add (hu_diff.sqrt hu_pos.ne')).div_const 2).congr_of_eventuallyEq hev_eq
    have hderiv_zero : HasDerivAt (dominantGrowthRate2D M δ) 0 k_star :=
      (IsLocalMax.deriv_eq_zero (Eventually.of_forall hk.le_all)) ▸ hdom_diff.hasDerivAt
    let Q : ℝ → ℝ := fun k ↦ (dominantGrowthRate2D M δ k) ^ 2 -
      (M.trace - k ^ 2 * (1 + δ)) * dominantGrowthRate2D M δ k +
      (δ * k ^ 4 - (δ * M 0 0 + M 1 1) * k ^ 2 + M.det)
    have hQ_ev : Q =ᶠ[𝓝 k_star] 0 := by
      filter_upwards [hnhds_pos] with k hk_u
      dsimp only [Q, Pi.zero_apply]
      rw [dominantGrowthRate2D_eq, show TauCeti.PDE.dispersionDisc M δ (k ^ 2) = u (k ^ 2) from rfl,
        max_eq_left hk_u.le, TauCeti.PDE.dispersionAlpha_def]
      have hsq_u : (Real.sqrt (u (k ^ 2))) ^ 2 = (M.trace - k ^ 2 * (1 + δ)) ^ 2 -
          4 * (δ * (k ^ 2) ^ 2 - (δ * M 0 0 + M 1 1) * k ^ 2 + M.det) := by
        rw [Real.sq_sqrt hk_u.le, show u (k ^ 2) = TauCeti.PDE.dispersionDisc M δ (k ^ 2) from rfl,
          TauCeti.PDE.dispersionDisc_def, TauCeti.PDE.dispersionAlpha_def,
          TauCeti.PDE.dispersionBeta_def]
      linear_combination (1 / 4 : ℝ) * hsq_u
    have hk_sq_d : HasDerivAt (fun k : ℝ ↦ k ^ 2) (2 * k_star) k_star :=
      (hasDerivAt_pow 2 k_star).congr_deriv (by ring)
    have hk_pow4_d : HasDerivAt (fun k : ℝ ↦ k ^ 4) (4 * k_star ^ 3) k_star :=
      (hasDerivAt_pow 4 k_star).congr_deriv (by ring)
    have hα_d : HasDerivAt (fun k : ℝ ↦ M.trace - k ^ 2 * (1 + δ))
        (-(2 * k_star * (1 + δ))) k_star :=
      ((hk_sq_d.mul_const (1 + δ)).const_sub M.trace).congr_deriv (by ring)
    have hβ_d : HasDerivAt (fun k : ℝ ↦ δ * k ^ 4 - (δ * M 0 0 + M 1 1) * k ^ 2 + M.det)
        (δ * (4 * k_star ^ 3) - (δ * M 0 0 + M 1 1) * (2 * k_star)) k_star :=
      (((hk_pow4_d.const_mul δ).sub (hk_sq_d.const_mul (δ * M 0 0 + M 1 1))).add_const
        M.det).congr_deriv (by ring)
    have hQ_d : HasDerivAt Q (2 * k_star * ((1 + δ) * dominantGrowthRate2D M δ k_star +
        2 * δ * k_star ^ 2 - (δ * M 0 0 + M 1 1))) k_star :=
      (((hderiv_zero.fun_pow 2).sub (hα_d.fun_mul hderiv_zero)).add hβ_d).congr_deriv (by ring)
    have hlin_rel : (1 + δ) * dominantGrowthRate2D M δ k_star +
        2 * δ * k_star ^ 2 - (δ * M 0 0 + M 1 1) = 0 :=
      (mul_eq_zero.mp (hQ_d.unique ((hasDerivAt_const k_star (0 : ℝ)).congr_of_eventuallyEq
        hQ_ev))).resolve_left (by positivity)
    refine ⟨hk_pos, him_zero, ?_⟩
    field_simp [hδ.ne']; linarith

/-- **Sharp Homogeneous-Regime Criterion**: if `0 < δ`, `IsDominantWavenumber2D M δ k_star`, and
`M 0 0 * δ + M 1 1 ≤ (1 + δ) * dominantGrowthRate2D M δ 0`, then `k_star = 0`. -/
theorem dominant_wavenumber_eq_zero_of_le {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k_star : ℝ}
    (hδ : 0 < δ) (hk : IsDominantWavenumber2D M δ k_star)
    (hle : M 0 0 * δ + M 1 1 ≤ (1 + δ) * dominantGrowthRate2D M δ 0) : k_star = 0 := by
  rcases dominant_wavenumber_eq_zero_or_sq_eq hδ hk with rfl | ⟨hk_pos, _, hsq⟩
  · rfl
  · exfalso
    have h0_le := hk.2 0 le_rfl
    have hdiv : (M 0 0 * δ + M 1 1 - (1 + δ) * dominantGrowthRate2D M δ k_star) / (2 * δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hsq_nonpos : k_star ^ 2 ≤ 0 := by
      rw [hsq]; linarith [show (M 0 0 * δ + M 1 1) / (2 * δ) -
          (1 + δ) / (2 * δ) * dominantGrowthRate2D M δ k_star =
        (M 0 0 * δ + M 1 1 - (1 + δ) * dominantGrowthRate2D M δ k_star) / (2 * δ) by ring]
    linarith [sq_pos_of_pos hk_pos]

/-- Under equal diffusivities (`δ = 1`), the only dominant wavenumber of any `2 × 2` matrix is
`0`. -/
theorem dominant_wavenumber_eq_zero_one {M : Matrix (Fin 2) (Fin 2) ℝ} {k_star : ℝ}
    (hk : IsDominantWavenumber2D M 1 k_star) : k_star = 0 := by
  refine dominant_wavenumber_eq_zero_of_le zero_lt_one hk ?_
  rw [dominantGrowthRate2D_eq, dispersionAlpha_zero_sq, Matrix.trace_fin_two]
  calc M 0 0 * 1 + M 1 1
      ≤ M 0 0 + M 1 1 + Real.sqrt (max (TauCeti.PDE.dispersionDisc M 1 (0 ^ 2)) 0) := by
        linarith [Real.sqrt_nonneg (max (TauCeti.PDE.dispersionDisc M 1 (0 ^ 2)) 0)]
    _ = (1 + 1) *
        ((M 0 0 + M 1 1 + Real.sqrt (max (TauCeti.PDE.dispersionDisc M 1 (0 ^ 2)) 0)) / 2) := by
        ring

/-! ### 5. Concrete Pre-Tipping, Pre-Turing, and Critical Bifurcation Witnesses -/

/-- Pre-tipping Jacobian `[[-(1 / 10), 1], [0, -2]]` near a saddle-node tipping point. -/
noncomputable def preTippingMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(1 / 10), 1], ![0, -2]]
theorem preTippingMatrix_def : preTippingMatrix = Matrix.of ![![-(1 / 10), 1], ![0, -2]] := rfl

/-- `preTippingMatrix` at `δ = 1 / 2` is dispersion-stable with unique dominant `k_star = 0`. -/
theorem isDispersionStable_and_dominant_zero_preTippingMatrix :
    IsDispersionStable preTippingMatrix (1 / 2) ∧
      IsDominantWavenumber2D preTippingMatrix (1 / 2) 0 ∧
      ∀ k_star : ℝ, IsDominantWavenumber2D preTippingMatrix (1 / 2) k_star → k_star = 0 := by
  have hstab : IsDispersionStable preTippingMatrix (1 / 2) := by
    rw [isDispersionStable_iff_routhHurwitz (by norm_num : (0 : ℝ) < 1 / 2), preTippingMatrix_def]
    refine ⟨?_, ?_, Or.inl ?_⟩ <;> norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]
  have huniq : ∀ k_star : ℝ,
      IsDominantWavenumber2D preTippingMatrix (1 / 2) k_star → k_star = 0 := fun k_star hk ↦ by
    refine dominant_wavenumber_eq_zero_of_le (by norm_num) hk ?_
    rw [dominantGrowthRate2D_eq, dispersionAlpha_zero_sq, dispersionDisc_zero_sq,
      show preTippingMatrix.trace = -(21 / 10) by
        rw [preTippingMatrix_def]; norm_num [Matrix.trace_fin_two],
      show (-(21 / 10) : ℝ) ^ 2 - 4 * preTippingMatrix.det = (19 / 10 : ℝ) ^ 2 by
        rw [preTippingMatrix_def]; norm_num [Matrix.det_fin_two],
      max_eq_left (by positivity), Real.sqrt_sq (by norm_num), preTippingMatrix_def]; norm_num
  obtain ⟨k_star, hk_star⟩ :=
    exists_isDominantWavenumber2D preTippingMatrix (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨hstab, huniq k_star hk_star ▸ hk_star, huniq⟩

/-- Pre-Turing activator-inhibitor Jacobian `[[1, -2], [3 / 2, -2]]` (`trace = -1`, `det = 1`). -/
noncomputable def preTuringMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![3 / 2, -2]]
theorem preTuringMatrix_def : preTuringMatrix = Matrix.of ![![1, -2], ![3 / 2, -2]] := rfl

/-- **Non-Vacuity of Pre-Bifurcation Turing Early Warning**: `preTuringMatrix` at `δ = 6` is
strictly dispersion-stable across all wavenumbers, yet its dominant perturbation wavenumber
satisfies `0 < k_star`, `(dispersionEigenvaluePlus ...).im = 0`, and the Turing-approach
wavenumber identity. -/
theorem exists_pos_dominantWavenumber_preTuringMatrix :
    IsDispersionStable preTuringMatrix 6 ∧
      ∃ k_star : ℝ, IsDominantWavenumber2D preTuringMatrix 6 k_star ∧ 0 < k_star ∧
        dominantGrowthRate2D preTuringMatrix 6 k_star < 0 ∧
        (dispersionEigenvaluePlus preTuringMatrix 6 k_star).im = 0 ∧
        k_star ^ 2 = (preTuringMatrix 0 0 * 6 + preTuringMatrix 1 1) / (2 * 6) -
          (1 + 6) / (2 * 6) * dominantGrowthRate2D preTuringMatrix 6 k_star := by
  have hstab : IsDispersionStable preTuringMatrix 6 := by
    rw [isDispersionStable_iff_routhHurwitz (by norm_num : (0 : ℝ) < 6), preTuringMatrix_def]
    refine ⟨?_, ?_, Or.inr ?_⟩ <;> norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]
  obtain ⟨k_star, hk_star⟩ :=
    exists_isDominantWavenumber2D preTuringMatrix (by norm_num : (0 : ℝ) < 6)
  have hg0 : dominantGrowthRate2D preTuringMatrix 6 0 = -(1 / 2) := by
    rw [dominantGrowthRate2D_eq, dispersionAlpha_zero_sq, dispersionDisc_zero_sq,
      show preTuringMatrix.trace = -1 by rw [preTuringMatrix_def]; norm_num [Matrix.trace_fin_two],
      show (-1 : ℝ) ^ 2 - 4 * preTuringMatrix.det = -3 by
        rw [preTuringMatrix_def]; norm_num [Matrix.det_fin_two],
      max_eq_right (by norm_num), Real.sqrt_zero]; norm_num
  have hg1_gt : dominantGrowthRate2D preTuringMatrix 6 0 <
      dominantGrowthRate2D preTuringMatrix 6 1 := by
    rw [hg0, dominantGrowthRate2D_eq,
      show TauCeti.PDE.dispersionAlpha preTuringMatrix 6 (1 ^ 2) = -8 by
        rw [TauCeti.PDE.dispersionAlpha_def, preTuringMatrix_def]; norm_num [Matrix.trace_fin_two],
      show TauCeti.PDE.dispersionDisc preTuringMatrix 6 (1 ^ 2) = 52 by
        rw [TauCeti.PDE.dispersionDisc_def, TauCeti.PDE.dispersionAlpha_def,
          TauCeti.PDE.dispersionBeta_def, preTuringMatrix_def]
        norm_num [Matrix.trace_fin_two, Matrix.det_fin_two],
      max_eq_left (by norm_num)]
    linarith [(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (7 : ℝ) ^ 2 < 52))]
  have hk_ne_zero : k_star ≠ 0 := fun hk0 ↦ by subst hk0; linarith [hk_star.2 1 zero_le_one]
  rcases dominant_wavenumber_eq_zero_or_sq_eq (by norm_num : (0 : ℝ) < 6) hk_star with
      hk0 | ⟨hk_pos, him, hsq⟩
  · exact False.elim (hk_ne_zero hk0)
  · exact ⟨hstab, k_star, hk_star, hk_pos,
      (isDispersionStable_iff_dominantGrowthRate2D_neg preTuringMatrix 6).mp hstab k_star hk_pos.le,
      him, hsq⟩

/-- Critical Turing bifurcation Jacobian `[[1, -2], [9 / 8, -2]]` at diffusivity `δ = 4`. -/
noncomputable def criticalTuringMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -2], ![9 / 8, -2]]
theorem criticalTuringMatrix_def :
    criticalTuringMatrix = Matrix.of ![![1, -2], ![9 / 8, -2]] := rfl

/-- `criticalTuringMatrix` at `δ = 4` has exact critical Turing bifurcation wavenumber `k_c = 1 / 2`
with `M.trace < 0`, `0 < M.det`, and `(dispersionEigenvaluePlus ... (1 / 2)).im = 0`. -/
theorem isCriticalBifurcationWavenumber_criticalTuringMatrix :
    criticalTuringMatrix.trace < 0 ∧ 0 < criticalTuringMatrix.det ∧
      IsCriticalBifurcationWavenumber criticalTuringMatrix 4 (1 / 2) ∧
      (dispersionEigenvaluePlus criticalTuringMatrix 4 (1 / 2)).im = 0 := by
  have htr : criticalTuringMatrix.trace < 0 := by
    rw [criticalTuringMatrix_def]; norm_num [Matrix.trace_fin_two]
  have hc_pos :
      (0 : ℝ) < 1 / 2 ∧ IsCriticalBifurcationWavenumber criticalTuringMatrix 4 (1 / 2) := by
    rw [isCriticalBifurcationWavenumber_pos_iff (by norm_num : (0 : ℝ) < 4) htr,
      criticalTuringMatrix_def]
    refine ⟨by norm_num, by norm_num, ?_⟩
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    rw [show (4 * (1 : ℝ) + -2) / (2 * 4) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hdet, him⟩ :=
    isCriticalBifurcationWavenumber_pos_det_pos_and_im_eq_zero (by norm_num) htr hc_pos.1 hc_pos.2
  exact ⟨htr, hdet, hc_pos.2, him⟩

end Papers.arxiv_2510_01959
end
