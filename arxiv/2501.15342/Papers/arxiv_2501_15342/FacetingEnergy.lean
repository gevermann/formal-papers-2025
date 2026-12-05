module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinh Nguyen, Keith Promislow, Brian Wetton,
   "Quasisteady patterns in interfaces: Folding and Faceting", arXiv:2501.15342v1,
   https://arxiv.org/abs/2501.15342v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2501_15342.FirstOrderEnergy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Faceting Energy, Phase-Plane Equilibria, and Heteroclinic Front Profiles

Allen–Cahn curvature faceting energy with perimeter penalty, intrinsic variational gradient,
$L^2(\mathbb{S})$ gradient-flow normal velocity and energy dissipation, phase-plane first-integral
equilibria, and smooth modified heteroclinic front profiles for closed planar curves in
`arXiv:2501.15342v1` (*Quasisteady patterns in interfaces: Folding and Faceting* by Vinh Nguyen,
Keith Promislow, and Brian Wetton), formalized under standard Lean axioms.

## Main declarations

- `facetingDensity`, `facetingEnergy`, `facetingIntrinsicGrad`, `facetingNormalVelocity`:
  faceting energy $\mathcal{E}_{\mathrm{Fc}}$, intrinsic gradient
  $\nabla_{\mathrm{I}} \mathcal{E}_{\mathrm{Fc}}$, and normal velocity
  $\mathbb{V}^n_{\mathrm{Fc}}$.
- `hasDerivAt_facetingEnergy`, `facetingEnergy_dissipation`: exact first variation and
  tangential-velocity-independent gradient-flow energy dissipation.
- `facetingIntegratingFactor_eq_zero`, `exists_facetingFirstIntegral`,
  `facetingMetricVar_eq_of_firstIntegral`, `facetingNormalVelocity_eq_of_critical_firstIntegral`,
  `facetingNormalVelocity_eq_zero_of_length_tuned`: critical-point integrating factor, first
  integral, sharp equilibrium metric variation and normal velocity, and perimeter tuning.
- `paperFacetingMetricVar`, `paperFacetingEqNormalVelocity`, `circleDoubleWell`,
  `facetingCircleEquilibrium_ne_paper`: closed-circle counterexample to the sign and
  curvature-factor omissions in Section 4.1.
- `ModifiedFrontProfile`, `cutoffFrontProfile`, `modifiedFrontProfile_cutoffFrontProfile`,
  `allenCahnDoubleWell`, `allenCahnHeteroclinic`, `modifiedFrontProfile_allenCahn`: smooth monotone
  heteroclinic cutoff profile and explicit Allen–Cahn double-well witness.

## Source correspondence

Section 4 and Section 4.1 (`IA.tex:788-837`: `\eqref{e:Facet}`, `\eqref{e:Facet-NV}`,
`\eqref{e:Facet-CP}`, `\eqref{e:Fint}`, `\eqref{e:psi_h}`, and lines 819–837):
- `facetingEnergy`, `facetingIntrinsicGrad`, `facetingNormalVelocity`: `\eqref{e:Facet}` and
  `\eqref{e:Facet-NV}` (`IA.tex:792-806`).
- `facetingIntegratingFactor_eq_zero`, `exists_facetingFirstIntegral`,
  `facetingMetricVar_eq_of_firstIntegral`, `facetingNormalVelocity_eq_of_critical_firstIntegral`,
  `facetingNormalVelocity_eq_zero_of_length_tuned`: `\eqref{e:Facet-CP}`, `\eqref{e:Fint}`, and
  `IA.tex:811-825`.
- `paperFacetingMetricVar`, `paperFacetingEqNormalVelocity`, `facetingCircleEquilibrium_ne_paper`:
  `IA.tex:821` and `IA.tex:824`.
- `ModifiedFrontProfile`, `cutoffFrontProfile`, `allenCahnDoubleWell`, `allenCahnHeteroclinic`,
  `modifiedFrontProfile_allenCahn`: `\eqref{e:psi_h}` (`IA.tex:827-837`).

## Formalization Notes

In `arXiv:2501.15342v1` (`IA.tex:821` and `IA.tex:824`), substituting the first integral
$\frac{\alpha^2}{2}|\nabla_s \psi|^2 - W(\psi) = \nu_1 \psi + \nu_2$ into
$g \partial_g \mathcal{E}_{\mathrm{Fc}}(\psi)$ omits a minus sign on $\nu_1 \psi + \nu_2$, and the
resulting reduction of $\mathbb{V}^n_{\mathrm{Fc}}(\psi)$ flips the sign of $\nu_2$ and omits the
curvature factor $\psi(s)$, proven on `unitPerimeterCircle` in
`facetingCircleEquilibrium_ne_paper`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)

/-! ### Internal calculus helpers -/

private lemma integral_sub_eq_zero' {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : (∫ s in (0 : ℝ)..1, (f₁ s - f₂ s)) = 0) :
    (∫ s in (0 : ℝ)..1, f₁ s) = ∫ s in (0 : ℝ)..1, f₂ s := by
  rwa [intervalIntegral.integral_sub (hf₁.intervalIntegrable 0 1) (hf₂.intervalIntegrable 0 1),
    sub_eq_zero] at h

private lemma hasDerivAt_curveLength {g : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    HasDerivAt (fun t ↦ curveLength (fun s ↦ g s t))
      (∫ s in (0 : ℝ)..1, deriv (fun τ ↦ g s τ) t₀) t₀ := by
  let g' : ℝ → ℝ → ℝ := fun t s ↦ fderiv ℝ (Function.uncurry g) (s, t) (0, 1)
  have hg'c : Continuous (Function.uncurry g') :=
    ((hg.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous.comp
      (continuous_snd.prodMk continuous_fst)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1) |>.prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hg'c.continuousOn
  have hgc (t : ℝ) : Continuous (fun s ↦ g s t) :=
    hg.continuous.comp (continuous_id.prodMk continuous_const)
  have hd (s t : ℝ) : HasDerivAt (fun τ ↦ g s τ) (g' t s) t := by
    have hp : HasDerivAt (fun τ ↦ (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
    simpa [g', Function.comp_def] using
      (hg.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t hp
  refine ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t ↦ (hgc t).aestronglyMeasurable)
    ((hgc t₀).intervalIntegrable 0 1)
    (hg'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun s hs t ht ↦ hB (t, s) ⟨ht, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const (Eventually.of_forall fun s _ t _ ↦ hd s t)).2).congr_deriv
    (intervalIntegral.integral_congr fun s _ ↦ (hd s t₀).deriv.symm)

private lemma contDiff_partial_time {m n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiff ℝ m (Function.uncurry f)) (hmn : n + 1 ≤ m) :
    ContDiff ℝ n (fun s ↦ deriv (fun τ ↦ f s τ) t₀) := by
  have heq : (fun s ↦ deriv (fun τ ↦ f s τ) t₀) =
      fun s ↦ fderiv ℝ (Function.uncurry f) (s, t₀) (0, 1) := funext fun s ↦ by
    have hp : HasDerivAt (fun τ ↦ (s, τ)) ((0 : ℝ), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ s).prodMk (hasDerivAt_id' t₀)
    simpa [Function.comp_def] using
      ((hf.of_le hmn).differentiable (by simp) (s, t₀)).hasFDerivAt.comp_hasDerivAt t₀ hp |>.deriv
  rw [heq]; exact ((hf.fderiv_right hmn).clm_apply contDiff_const).comp
    (contDiff_id.prodMk contDiff_const)

private lemma surfaceGrad_energyDensity_sub {α : ℝ} {W ψ g : ℝ → ℝ} {s : ℝ}
    (hW : ContDiff ℝ 1 W) (hψ : ContDiff ℝ 2 ψ) (hg : ContDiff ℝ 1 g) (hg_ne : ∀ u, g u ≠ 0) :
    surfaceGrad g (fun u ↦ α ^ 2 / 2 * surfaceGrad g ψ u ^ 2 - W (ψ u)) s =
      (α ^ 2 * surfaceLaplacian g ψ s - deriv W (ψ s)) * surfaceGrad g ψ s := by
  let p := surfaceGrad g ψ
  have hp : ContDiff ℝ 1 p := contDiff_surfaceGrad_of hg le_rfl hg_ne hψ (by norm_num)
  have hd : HasDerivAt (fun u ↦ α ^ 2 / 2 * p u ^ 2 - W (ψ u))
      (α ^ 2 * p s * deriv p s - deriv W (ψ s) * deriv ψ s) s :=
    ((((hp.differentiable one_ne_zero s).hasDerivAt.pow 2).const_mul (α ^ 2 / 2)).congr_deriv
      (by ring)).sub ((hW.differentiable one_ne_zero (ψ s)).hasDerivAt.comp s
        (hψ.differentiable (by norm_num) s).hasDerivAt)
  rw [surfaceGrad_real_apply, hd.deriv,
    show surfaceLaplacian g ψ s = deriv p s / g s from surfaceGrad_real_apply g p s,
    show surfaceGrad g ψ s = deriv ψ s / g s from surfaceGrad_real_apply g ψ s]
  dsimp only [p]; rw [surfaceGrad_real_apply]; field_simp [hg_ne s]

/-! ### 1. Faceting energy, intrinsic gradient, normal velocity, and dissipation -/

/-- Allen–Cahn curvature density $f_{\mathrm{Fc}}(p, \kappa) = \frac{\alpha^2}{2}p^2 + W(\kappa)$.
-/
noncomputable def facetingDensity (α : ℝ) (W : ℝ → ℝ) (p κ : ℝ) : ℝ :=
  α ^ 2 / 2 * p ^ 2 + W κ

lemma facetingDensity_def (α : ℝ) (W : ℝ → ℝ) (p κ : ℝ) :
    facetingDensity α W p κ = α ^ 2 / 2 * p ^ 2 + W κ := rfl

private lemma densityPartial_faceting_zero (α : ℝ) (W : ℝ → ℝ) (q p k : ℝ) :
    densityPartial (liftFirstOrderDensity (facetingDensity α W)) 0 q p k = deriv W k := by
  rw [densityPartial_zero_apply]
  exact deriv_const_add (α ^ 2 / 2 * p ^ 2)

private lemma densityPartial_faceting_one (α : ℝ) (W : ℝ → ℝ) (q p k : ℝ) :
    densityPartial (liftFirstOrderDensity (facetingDensity α W)) 1 q p k = α ^ 2 * p := by
  rw [densityPartial_one_apply]
  exact ((((hasDerivAt_id' p).pow 2).const_mul (α ^ 2 / 2)).add
    (hasDerivAt_const p (W k))).congr_deriv (by ring) |>.deriv

private lemma densityPartial_faceting_two (α : ℝ) (W : ℝ → ℝ) (q p k : ℝ) :
    densityPartial (liftFirstOrderDensity (facetingDensity α W)) 2 q p k = 0 := by
  rw [densityPartial_two_apply]
  exact deriv_const q (facetingDensity α W p k)

/-- Faceting energy $\mathcal{E}_{\mathrm{Fc}}(\kappa, g) = \frac{\beta}{2}(|\Gamma| - L_*)^2 +
\int_{\mathbb{S}} \bigl(\frac{\alpha^2}{2}|\nabla_s \kappa|^2 + W(\kappa)\bigr)\,\mathrm{d}\sigma$.
-/
noncomputable def facetingEnergy (α β Ls : ℝ) (W κ g : ℝ → ℝ) : ℝ :=
  β / 2 * (curveLength g - Ls) ^ 2 + firstOrderEnergy (facetingDensity α W) κ g

lemma facetingEnergy_def (α β Ls : ℝ) (W κ g : ℝ → ℝ) :
    facetingEnergy α β Ls W κ g =
      β / 2 * (curveLength g - Ls) ^ 2 + firstOrderEnergy (facetingDensity α W) κ g := rfl

/-- Intrinsic variational gradient $\nabla_{\mathrm{I}} \mathcal{E}_{\mathrm{Fc}}(\kappa, g)$. -/
noncomputable def facetingIntrinsicGrad (α β Ls : ℝ) (W κ g : ℝ → ℝ) : PairFn :=
  (fun s ↦ -α ^ 2 * surfaceLaplacian g κ s + deriv W (κ s),
   fun s ↦ (-(α ^ 2 / 2) * surfaceGrad g κ s ^ 2 + W (κ s) + β * (curveLength g - Ls)) / g s)

@[simp, grind =] lemma facetingIntrinsicGrad_fst_apply (α β Ls : ℝ) (W κ g : ℝ → ℝ) (s : ℝ) :
    (facetingIntrinsicGrad α β Ls W κ g).1 s = -α ^ 2 * surfaceLaplacian g κ s + deriv W (κ s) :=
  rfl

@[simp, grind =] lemma facetingIntrinsicGrad_snd_apply (α β Ls : ℝ) (W κ g : ℝ → ℝ) (s : ℝ) :
    (facetingIntrinsicGrad α β Ls W κ g).2 s =
      (-(α ^ 2 / 2) * surfaceGrad g κ s ^ 2 + W (κ s) + β * (curveLength g - Ls)) / g s := rfl

/-- Decomposition of `facetingIntrinsicGrad` into `firstOrderIntrinsicGrad` and the perimeter
penalty variation. -/
theorem facetingIntrinsicGrad_eq_firstOrderIntrinsicGrad (α β Ls : ℝ) (W κ g : ℝ → ℝ) (s : ℝ) :
    (facetingIntrinsicGrad α β Ls W κ g).1 s =
      (firstOrderIntrinsicGrad (facetingDensity α W) κ g).1 s ∧
    (facetingIntrinsicGrad α β Ls W κ g).2 s =
      (firstOrderIntrinsicGrad (facetingDensity α W) κ g).2 s +
        β * (curveLength g - Ls) / g s := by
  refine ⟨?_, ?_⟩
  · rw [firstOrderIntrinsicGrad_fst_apply, facetingIntrinsicGrad_fst_apply]
    simp only [densityPartial_faceting_one, densityPartial_faceting_zero]
    have hsm := surfaceGrad_smul_const g (α ^ 2) (surfaceGrad g κ) s
    simp only [smul_eq_mul] at hsm; rw [hsm, ← surfaceLaplacian_def]; ring
  · rw [firstOrderIntrinsicGrad_snd_apply, facetingIntrinsicGrad_snd_apply]
    simp only [densityPartial_faceting_one, facetingDensity_def]; ring

/-- Gradient-flow normal velocity $\mathbb{V}^n_{\mathrm{Fc}}$ of the faceting energy. -/
noncomputable def facetingNormalVelocity (α β Ls : ℝ) (W κ g : ℝ → ℝ) (s : ℝ) : ℝ :=
  -surfaceHelmholtz κ g (fun u ↦ -α ^ 2 * surfaceLaplacian g κ u + deriv W (κ u)) s -
    κ s * (-(α ^ 2 / 2) * surfaceGrad g κ s ^ 2 + W (κ s) + β * (curveLength g - Ls))

lemma facetingNormalVelocity_def (α β Ls : ℝ) (W κ g : ℝ → ℝ) (s : ℝ) :
    facetingNormalVelocity α β Ls W κ g s =
      -surfaceHelmholtz κ g (fun u ↦ -α ^ 2 * surfaceLaplacian g κ u + deriv W (κ u)) s -
        κ s * (-(α ^ 2 / 2) * surfaceGrad g κ s ^ 2 + W (κ s) + β * (curveLength g - Ls)) := rfl

/-- `facetingNormalVelocity` equals the negated normal component of
$\mathcal{M}^\dagger(\nabla_{\mathrm{I}} \mathcal{E}_{\mathrm{Fc}})$. -/
theorem facetingNormalVelocity_eq_neg_extrinsicToIntrinsicAdj_fst {α β Ls : ℝ} {W κ g : ℝ → ℝ}
    {s : ℝ} (hg_ne : g s ≠ 0) :
    facetingNormalVelocity α β Ls W κ g s =
      -(extrinsicToIntrinsicAdj κ g (facetingIntrinsicGrad α β Ls W κ g)).1 s := by
  rw [extrinsicToIntrinsicAdj_fst_apply, facetingNormalVelocity_def,
    facetingIntrinsicGrad_snd_apply]
  change -surfaceHelmholtz κ g (facetingIntrinsicGrad α β Ls W κ g).1 s - _ = _
  field_simp [hg_ne]; ring

/-- The tangential component of $\mathcal{M}^\dagger(\nabla_{\mathrm{I}} \mathcal{E}_{\mathrm{Fc}})$
vanishes identically by the `surfaceGrad` chain rule. -/
theorem extrinsicToIntrinsicAdj_facetingIntrinsicGrad_snd_eq_zero {α β Ls : ℝ} {W κ g : ℝ → ℝ}
    (hW : ContDiff ℝ 1 W) (hκ : ContDiff ℝ 2 κ) (hg : ContDiff ℝ 1 g) (hg_ne : ∀ u, g u ≠ 0)
    (s : ℝ) :
    (extrinsicToIntrinsicAdj κ g (facetingIntrinsicGrad α β Ls W κ g)).2 s = 0 := by
  have hmul : (fun u ↦ g u * (facetingIntrinsicGrad α β Ls W κ g).2 u) =
      fun u ↦ -(α ^ 2 / 2 * surfaceGrad g κ u ^ 2 - W (κ u)) + β * (curveLength g - Ls) :=
    funext fun u ↦ by rw [facetingIntrinsicGrad_snd_apply, mul_div_cancel₀ _ (hg_ne u)]; ring
  have hd : DifferentiableAt ℝ (fun u ↦ -(α ^ 2 / 2 * surfaceGrad g κ u ^ 2 - W (κ u))) s := by
    have hp := contDiff_surfaceGrad_of hg le_rfl hg_ne hκ (by norm_num)
    exact (((hp.differentiable one_ne_zero s).pow 2).const_mul (α ^ 2 / 2) |>.sub
      ((hW.differentiable one_ne_zero (κ s)).comp s (hκ.differentiable (by norm_num) s))).neg
  rw [extrinsicToIntrinsicAdj_snd_apply, hmul,
    surfaceGrad_add hd (differentiableAt_const _) g, surfaceGrad_const, add_zero,
    surfaceGrad_neg, surfaceGrad_energyDensity_sub hW hκ hg hg_ne, facetingIntrinsicGrad_fst_apply]
  ring

/-- Exact first variation of `facetingEnergy` along a smooth $1$-periodic curve variation
$(\kappa_t, g_t)$ with $(\partial_t \kappa, \partial_t g)|_{t_0} = U_1$. -/
theorem hasDerivAt_facetingEnergy {α β Ls : ℝ} {W : ℝ → ℝ} {κ g : ℝ → ℝ → ℝ} {U₁ : PairFn}
    {t₀ : ℝ} (hW : ContDiff ℝ 1 W) (hκ : ContDiff ℝ 3 (Function.uncurry κ))
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hκ_per : Periodic (fun s ↦ κ s t₀) 1)
    (hg_per : Periodic (fun s ↦ g s t₀) 1) (hg_ne : ∀ s, g s t₀ ≠ 0)
    (hU₁κ_per : Periodic U₁.1 1)
    (hU₁ : (fun s ↦ deriv (fun τ ↦ κ s τ) t₀, fun s ↦ deriv (fun τ ↦ g s τ) t₀) = U₁) :
    HasDerivAt (fun t ↦ facetingEnergy α β Ls W (fun s ↦ κ s t) (fun s ↦ g s t))
      (surfacePairInner (fun s ↦ g s t₀)
        (facetingIntrinsicGrad α β Ls W (fun s ↦ κ s t₀) (fun s ↦ g s t₀)) U₁) t₀ := by
  let κ₀ := fun s ↦ κ s t₀; let g₀ := fun s ↦ g s t₀
  have hg₀_ne (s : ℝ) : g₀ s ≠ 0 := hg_ne s
  let F := liftFirstOrderDensity (facetingDensity α W)
  have hF : ContDiff ℝ 1 (densityUncurry3 F) :=
    (contDiff_const.mul (contDiff_fst.comp contDiff_snd |>.pow 2)).add
      (hW.comp (contDiff_snd.comp contDiff_snd))
  have hFO := hasDerivAt_localIntrinsicEnergy_family_raw hF hκ hg hg_ne
  dsimp only at hFO; rw [hU₁] at hFO
  have hg' (s : ℝ) : deriv (fun τ ↦ g s τ) t₀ = U₁.2 s := congrFun (congrArg Prod.snd hU₁) s
  have hL : HasDerivAt (fun t ↦ curveLength (fun s ↦ g s t)) (∫ s in (0 : ℝ)..1, U₁.2 s) t₀ := by
    simpa only [hg'] using hasDerivAt_curveLength (t₀ := t₀) (hg.of_le (by norm_num))
  have hperim : HasDerivAt (fun t ↦ β / 2 * (curveLength (fun s ↦ g s t) - Ls) ^ 2)
      (β * (curveLength g₀ - Ls) * ∫ s in (0 : ℝ)..1, U₁.2 s) t₀ :=
    (((hL.sub_const Ls).pow 2).const_mul (β / 2)).congr_deriv (by ring)
  have hκ_sl : ContDiff ℝ 3 κ₀ := hκ.comp (contDiff_id.prodMk contDiff_const)
  have hg_sl : ContDiff ℝ 2 g₀ := hg.comp (contDiff_id.prodMk contDiff_const)
  have hU₁κ_cd : ContDiff ℝ 1 U₁.1 :=
    congrArg Prod.fst hU₁ ▸ contDiff_partial_time hκ (by norm_num)
  have hU₁g_cd : ContDiff ℝ 0 U₁.2 :=
    congrArg Prod.snd hU₁ ▸ contDiff_partial_time hg (by norm_num)
  have hp_cd : ContDiff ℝ 1 (fun s ↦ α ^ 2 * surfaceGrad g₀ κ₀ s) :=
    contDiff_const.mul
      (contDiff_surfaceGrad_of (hg_sl.of_le (by norm_num)) le_rfl hg₀_ne hκ_sl (by norm_num))
  have hibp := integral_ibp_surfaceGrad_eq_zero (hg_sl.of_le (by norm_num)) hg₀_ne hp_cd hU₁κ_cd
    (fun s ↦ by rw [periodic_surfaceGrad hg_per hκ_per s]) hU₁κ_per
  change HasDerivAt (fun t ↦ β / 2 * (curveLength (fun s ↦ g s t) - Ls) ^ 2 +
    localIntrinsicEnergy F (fun s ↦ κ s t) (fun s ↦ g s t)) _ t₀
  refine (hperim.add hFO).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul, surfaceIntegral_def, surfacePairInner_def]
  have hc1 := hκ_sl.continuous; have hc2 := hg_sl.continuous
  have hcU1 := hU₁κ_cd.continuous; have hcU2 := hU₁g_cd.continuous
  have hcdW : Continuous (fun s ↦ deriv W (κ₀ s)) := (hW.continuous_deriv le_rfl).comp hc1
  have hcW : Continuous (fun s ↦ W (κ₀ s)) := hW.continuous.comp hc1
  have hcGκ := (contDiff_surfaceGrad_of (n := 0) hg_sl (by norm_num) hg₀_ne hκ_sl
    (by norm_num)).continuous
  have hcLκ := (contDiff_surfaceLaplacian_of (n := 0) hg_sl (by norm_num) hg₀_ne hκ_sl
    (by norm_num)).continuous
  have hcGU1 := (contDiff_surfaceGrad_of (n := 0) hg_sl (by norm_num) hg₀_ne hU₁κ_cd
    le_rfl).continuous
  have hraw_c : Continuous (fun s ↦ g₀ s • ((∑ i : Fin 3, densityPartial F i
      (surfaceLaplacian g₀ κ₀ s) (surfaceGrad g₀ κ₀ s) (κ₀ s) * curvGradVar₁ κ₀ g₀ U₁ i s) +
      F (surfaceLaplacian g₀ κ₀ s) (surfaceGrad g₀ κ₀ s) (κ₀ s) *
        (deriv (fun τ ↦ g s τ) t₀ / g₀ s))) := by
    simp only [Fin.sum_univ_three, densityPartial_faceting_zero, densityPartial_faceting_one,
      densityPartial_faceting_two, curvGradVar₁_zero_apply, curvGradVar₁_one_apply, zero_mul,
      add_zero, F, facetingDensity_def, smul_eq_mul, hg']
    fun_prop (disch := intro s; exact hg₀_ne s)
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (hraw_c.intervalIntegrable 0 1)]
  refine integral_sub_eq_zero' ((by fun_prop : Continuous fun s ↦ _).add hraw_c)
    (by simp only [facetingIntrinsicGrad_fst_apply, facetingIntrinsicGrad_snd_apply]
        fun_prop (disch := intro s; exact hg₀_ne s)) ?_
  have hgrad_smul (s : ℝ) :
      surfaceGrad g₀ (fun u ↦ α ^ 2 * surfaceGrad g₀ κ₀ u) s =
        α ^ 2 * surfaceLaplacian g₀ κ₀ s := by
    have hsm := surfaceGrad_smul_const g₀ (α ^ 2) (surfaceGrad g₀ κ₀) s
    rwa [smul_eq_mul, ← surfaceLaplacian_def] at hsm
  have hdiff_eq : (fun s ↦ (β * (curveLength g₀ - Ls) * U₁.2 s + g₀ s • ((∑ i : Fin 3,
      densityPartial F i (surfaceLaplacian g₀ κ₀ s) (surfaceGrad g₀ κ₀ s) (κ₀ s) *
        curvGradVar₁ κ₀ g₀ U₁ i s) + F (surfaceLaplacian g₀ κ₀ s) (surfaceGrad g₀ κ₀ s) (κ₀ s) *
        (deriv (fun τ ↦ g s τ) t₀ / g₀ s))) - ((facetingIntrinsicGrad α β Ls W κ₀ g₀).1 s *
        U₁.1 s + (facetingIntrinsicGrad α β Ls W κ₀ g₀).2 s * U₁.2 s) * g₀ s) =
      fun s ↦ (surfaceGrad g₀ (fun u ↦ α ^ 2 * surfaceGrad g₀ κ₀ u) s * U₁.1 s +
        (α ^ 2 * surfaceGrad g₀ κ₀ s) * surfaceGrad g₀ U₁.1 s) * g₀ s := by
    ext s
    simp only [Fin.sum_univ_three, densityPartial_faceting_zero, densityPartial_faceting_one,
      densityPartial_faceting_two, curvGradVar₁_zero_apply, curvGradVar₁_one_apply, zero_mul,
      add_zero, F, facetingDensity_def, smul_eq_mul, hg', facetingIntrinsicGrad_fst_apply,
      facetingIntrinsicGrad_snd_apply, hgrad_smul s]
    field_simp [hg₀_ne s]; ring
  rw [hdiff_eq, hibp]

/-- Energy dissipation for the faceting gradient flow: along any smooth evolving closed curve with
normal velocity `facetingNormalVelocity` and arbitrary $C^1$ $1$-periodic tangential velocity
$\mathbb{V}^\tau$, $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}_{\mathrm{Fc}} =
-\int_0^1 (\mathbb{V}^n_{\mathrm{Fc}})^2 g\,\mathrm{d}s \le 0$. -/
theorem facetingEnergy_dissipation {α β Ls : ℝ} {W : ℝ → ℝ} {κ g : ℝ → ℝ → ℝ} {Vτ : ℝ → ℝ}
    {t₀ : ℝ} (hW : ContDiff ℝ 5 W) (hκ : ContDiff ℝ 3 (Function.uncurry κ))
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hκ_sl : ContDiff ℝ 6 (fun s ↦ κ s t₀))
    (hg_sl : ContDiff ℝ 5 (fun s ↦ g s t₀)) (hκ_per : Periodic (fun s ↦ κ s t₀) 1)
    (hg_per : Periodic (fun s ↦ g s t₀) 1) (hg_pos : ∀ s, 0 < g s t₀)
    (hVτ : ContDiff ℝ 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hevol : (fun s ↦ deriv (fun τ ↦ κ s τ) t₀, fun s ↦ deriv (fun τ ↦ g s τ) t₀) =
      extrinsicToIntrinsic (fun s ↦ κ s t₀) (fun s ↦ g s t₀)
        (facetingNormalVelocity α β Ls W (fun s ↦ κ s t₀) (fun s ↦ g s t₀), Vτ)) :
    let κ₀ := fun s ↦ κ s t₀
    let g₀ := fun s ↦ g s t₀
    let Vn := facetingNormalVelocity α β Ls W κ₀ g₀
    HasDerivAt (fun t ↦ facetingEnergy α β Ls W (fun s ↦ κ s t) (fun s ↦ g s t))
      (-surfaceInner g₀ Vn Vn) t₀ ∧
    deriv (fun t ↦ facetingEnergy α β Ls W (fun s ↦ κ s t) (fun s ↦ g s t)) t₀ ≤ 0 := by
  intro κ₀ g₀ Vn
  have hg_ne (s : ℝ) : g₀ s ≠ 0 := (hg_pos s).ne'
  have hκ₀_per : Periodic κ₀ 1 := hκ_per; have hg₀_per : Periodic g₀ 1 := hg_per
  let G := facetingIntrinsicGrad α β Ls W κ₀ g₀
  have hG1 : ContDiff ℝ 4 G.1 :=
    (contDiff_const.mul (contDiff_surfaceLaplacian_of hg_sl (by norm_num) hg_ne hκ_sl
      (by norm_num))).add (hW.deriv' (n := 4) |>.comp (hκ_sl.of_le (by norm_num)))
  have hG2 : ContDiff ℝ 5 G.2 :=
    (((contDiff_const.mul ((contDiff_surfaceGrad_of hg_sl le_rfl hg_ne hκ_sl
      (by norm_num)).pow 2)).add (hW.comp (hκ_sl.of_le (by norm_num)))).add
      contDiff_const).div hg_sl hg_ne
  have hG1_per : Periodic G.1 1 := fun s ↦ by
    change -α ^ 2 * surfaceLaplacian g₀ κ₀ (s + 1) + deriv W (κ₀ (s + 1)) = _
    rw [periodic_surfaceLaplacian hg₀_per hκ₀_per s, hκ₀_per s]; rfl
  have hG2_per : Periodic G.2 1 := fun s ↦ by
    change (-(α ^ 2 / 2) * surfaceGrad g₀ κ₀ (s + 1) ^ 2 + W (κ₀ (s + 1)) +
      β * (curveLength g₀ - Ls)) / g₀ (s + 1) = _
    rw [periodic_surfaceGrad hg₀_per hκ₀_per s, hκ₀_per s, hg₀_per s]; rfl
  have hVn_cd : ContDiff ℝ 2 Vn :=
    ((contDiff_surfaceLaplacian_of hg_sl (by norm_num) hg_ne hG1 (by norm_num)).neg.sub
      (((hκ_sl.of_le (by norm_num)).pow 2).mul (hG1.of_le (by norm_num)))).neg.sub
      ((hκ_sl.of_le (by norm_num)).mul (((contDiff_const.mul ((contDiff_surfaceGrad_of hg_sl
        (by norm_num) hg_ne hκ_sl (by norm_num)).pow 2)).add
        ((hW.of_le (by norm_num)).comp (hκ_sl.of_le (by norm_num)))).add contDiff_const))
  have hVn_per : Periodic Vn 1 := fun s ↦ by
    change facetingNormalVelocity α β Ls W κ₀ g₀ (s + 1) = Vn s
    rw [facetingNormalVelocity_def, show (fun u ↦ -α ^ 2 * surfaceLaplacian g₀ κ₀ u +
      deriv W (κ₀ u)) = G.1 from rfl, surfaceHelmholtz_def,
      periodic_surfaceLaplacian hg₀_per hG1_per s, hκ₀_per s, hG1_per s,
      periodic_surfaceGrad hg₀_per hκ₀_per s]; rfl
  have hU1_per : Periodic (extrinsicToIntrinsic κ₀ g₀ (Vn, Vτ)).1 1 := fun s ↦ by
    change surfaceHelmholtz κ₀ g₀ Vn (s + 1) + surfaceGrad g₀ κ₀ (s + 1) * Vτ (s + 1) = _
    rw [surfaceHelmholtz_def, periodic_surfaceLaplacian hg₀_per hVn_per s, hκ₀_per s, hVn_per s,
      periodic_surfaceGrad hg₀_per hκ₀_per s, hVτ_per s]; rfl
  have hd := hasDerivAt_facetingEnergy (α := α) (β := β) (Ls := Ls) (hW.of_le (by norm_num)) hκ hg
    hκ_per hg_per hg_ne hU1_per hevol
  have hadj := surfacePairInner_extrinsicToIntrinsic_eq (V := (Vn, Vτ)) (hκ_sl.of_le (by norm_num))
    (hg_sl.of_le (by norm_num)) hg₀_per hg_ne hVn_cd hVn_per hVτ hVτ_per
    (hG1.of_le (by norm_num)) hG1_per (hG2.of_le (by norm_num)) hG2_per
  have hd' : HasDerivAt (fun t ↦ facetingEnergy α β Ls W (fun s ↦ κ s t) (fun s ↦ g s t))
      (-surfaceInner g₀ Vn Vn) t₀ := by
    refine hd.congr_deriv ?_
    change surfacePairInner g₀ G (extrinsicToIntrinsic κ₀ g₀ (Vn, Vτ)) = -surfaceInner g₀ Vn Vn
    rw [surfacePairInner_comm, hadj, surfacePairInner_def, surfaceInner_def,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h1 := facetingNormalVelocity_eq_neg_extrinsicToIntrinsicAdj_fst (α := α) (β := β)
      (Ls := Ls) (W := W) (κ := κ₀) (hg_ne s)
    have h2 := extrinsicToIntrinsicAdj_facetingIntrinsicGrad_snd_eq_zero (α := α) (β := β)
      (Ls := Ls) (hW.of_le (by norm_num)) (hκ_sl.of_le (by norm_num))
      (hg_sl.of_le (by norm_num)) hg_ne s
    change ((Vn s * (extrinsicToIntrinsicAdj κ₀ g₀ G).1 s +
      Vτ s * (extrinsicToIntrinsicAdj κ₀ g₀ G).2 s) * g₀ s) = -(Vn s * Vn s * g₀ s)
    rw [h2, mul_zero, add_zero, show (extrinsicToIntrinsicAdj κ₀ g₀ G).1 s = -Vn s by linarith]
    ring
  refine ⟨hd', ?_⟩
  rw [hd'.deriv, neg_nonpos, surfaceInner_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
    mul_nonneg (mul_self_nonneg _) (hg_pos s).le

/-! ### 2. Phase-plane equilibria, first integral, repaired velocity, and circle errata -/

/-- Integrating-factor identity: if $\psi$ solves $\alpha^2 \Delta_s \psi - W'(\psi) = \nu_1$,
then $\nabla_s\bigl(\frac{\alpha^2}{2}|\nabla_s \psi|^2 - W(\psi) - \nu_1 \psi\bigr) = 0$. -/
theorem facetingIntegratingFactor_eq_zero {α ν₁ : ℝ} {W ψ g : ℝ → ℝ}
    (hW : ContDiff ℝ 1 W) (hψ : ContDiff ℝ 2 ψ) (hg : ContDiff ℝ 1 g) (hg_ne : ∀ u, g u ≠ 0)
    (hcp : ∀ u, α ^ 2 * surfaceLaplacian g ψ u - deriv W (ψ u) = ν₁) (s : ℝ) :
    surfaceGrad g (fun u ↦ α ^ 2 / 2 * surfaceGrad g ψ u ^ 2 - W (ψ u) - ν₁ * ψ u) s = 0 := by
  have hp := contDiff_surfaceGrad_of hg le_rfl hg_ne hψ (by norm_num)
  have hdψ : DifferentiableAt ℝ ψ s := hψ.differentiable (by norm_num) s
  have hd1 : DifferentiableAt ℝ (fun u ↦ α ^ 2 / 2 * surfaceGrad g ψ u ^ 2 - W (ψ u)) s :=
    (((hp.differentiable one_ne_zero s).pow 2).const_mul (α ^ 2 / 2)).sub
      ((hW.differentiable one_ne_zero (ψ s)).comp s hdψ)
  have hsm := surfaceGrad_smul_const g ν₁ ψ s
  simp only [smul_eq_mul] at hsm
  rw [surfaceGrad_sub hd1 (hdψ.const_mul ν₁) g, surfaceGrad_energyDensity_sub hW hψ hg hg_ne, hsm,
    hcp s]; ring

/-- Existence of the phase-plane first integral $\frac{\alpha^2}{2}|\nabla_s \psi|^2 - W(\psi) =
\nu_1 \psi + \nu_2$ for any solution of $\alpha^2 \Delta_s \psi - W'(\psi) = \nu_1$. -/
theorem exists_facetingFirstIntegral {α ν₁ : ℝ} {W ψ g : ℝ → ℝ}
    (hW : ContDiff ℝ 1 W) (hψ : ContDiff ℝ 2 ψ) (hg : ContDiff ℝ 1 g) (hg_ne : ∀ u, g u ≠ 0)
    (hcp : ∀ u, α ^ 2 * surfaceLaplacian g ψ u - deriv W (ψ u) = ν₁) :
    ∃ ν₂ : ℝ, ∀ s, α ^ 2 / 2 * surfaceGrad g ψ s ^ 2 - W (ψ s) = ν₁ * ψ s + ν₂ := by
  let H := fun u ↦ α ^ 2 / 2 * surfaceGrad g ψ u ^ 2 - W (ψ u) - ν₁ * ψ u
  have hp := contDiff_surfaceGrad_of hg le_rfl hg_ne hψ (by norm_num)
  have hH_diff : Differentiable ℝ H :=
    ((((contDiff_const.mul (hp.pow 2)).sub (hW.comp (hψ.of_le (by norm_num)))).sub
      (contDiff_const.mul (hψ.of_le (by norm_num))))).differentiable one_ne_zero
  have hdH (u : ℝ) : deriv H u = 0 := by
    have h0 := facetingIntegratingFactor_eq_zero hW hψ hg hg_ne hcp u
    rw [surfaceGrad_real_apply, div_eq_zero_iff] at h0; exact h0.resolve_right (hg_ne u)
  refine ⟨H 0, fun s ↦ ?_⟩
  have heq := is_const_of_deriv_eq_zero hH_diff hdH s 0
  dsimp only [H] at heq ⊢; linarith

/-- Sharp equilibrium arc-length variation: under the first integral
$\frac{\alpha^2}{2}|\nabla_s \psi|^2 - W(\psi) = \nu_1 \psi + \nu_2$, one has
$g \partial_g \mathcal{E}_{\mathrm{Fc}}(\psi) = -(\nu_1 \psi + \nu_2) + \beta(|\Gamma| - L_*)$. -/
theorem facetingMetricVar_eq_of_firstIntegral {α β Ls ν₁ ν₂ : ℝ} {W ψ g : ℝ → ℝ} {s : ℝ}
    (hg_ne : g s ≠ 0)
    (hfint : α ^ 2 / 2 * surfaceGrad g ψ s ^ 2 - W (ψ s) = ν₁ * ψ s + ν₂) :
    g s * (facetingIntrinsicGrad α β Ls W ψ g).2 s =
      -(ν₁ * ψ s + ν₂) + β * (curveLength g - Ls) := by
  rw [facetingIntrinsicGrad_snd_apply, mul_div_cancel₀ _ hg_ne]; linarith

/-- Sharp equilibrium normal velocity: when $\psi$ solves
$\alpha^2 \Delta_s \psi - W'(\psi) = \nu_1$ and satisfies the first integral
$\frac{\alpha^2}{2}|\nabla_s \psi|^2 - W(\psi) = \nu_1 \psi + \nu_2$, the $\nu_1 \psi^2$ terms
cancel and $\mathbb{V}^n_{\mathrm{Fc}}(\psi)(s) = \psi(s)\bigl(\nu_2 - \beta(|\Gamma| - L_*)\bigr)$.
-/
theorem facetingNormalVelocity_eq_of_critical_firstIntegral {α β Ls ν₁ ν₂ : ℝ} {W ψ g : ℝ → ℝ}
    (hcp : ∀ u, α ^ 2 * surfaceLaplacian g ψ u - deriv W (ψ u) = ν₁)
    (hfint : ∀ u, α ^ 2 / 2 * surfaceGrad g ψ u ^ 2 - W (ψ u) = ν₁ * ψ u + ν₂) (s : ℝ) :
    facetingNormalVelocity α β Ls W ψ g s = ψ s * (ν₂ - β * (curveLength g - Ls)) := by
  have h1 : (fun u ↦ -α ^ 2 * surfaceLaplacian g ψ u + deriv W (ψ u)) = fun _ ↦ -ν₁ :=
    funext fun u ↦ by linarith [hcp u]
  have h2 : -(α ^ 2 / 2) * surfaceGrad g ψ s ^ 2 + W (ψ s) = -(ν₁ * ψ s + ν₂) := by
    linarith [hfint s]
  rw [facetingNormalVelocity_def, h1, h2, surfaceHelmholtz_def, surfaceLaplacian_const]; ring

/-- Equilibrium perimeter tuning: when $\psi$ solves $\alpha^2 \Delta_s \psi - W'(\psi) = \nu_1$
with first-integral constant $\nu_2$ and $\beta(|\Gamma| - L_*) = \nu_2$, `facetingNormalVelocity`
vanishes identically. -/
theorem facetingNormalVelocity_eq_zero_of_length_tuned {α β Ls ν₁ ν₂ : ℝ} {W ψ g : ℝ → ℝ}
    (hcp : ∀ u, α ^ 2 * surfaceLaplacian g ψ u - deriv W (ψ u) = ν₁)
    (hfint : ∀ u, α ^ 2 / 2 * surfaceGrad g ψ u ^ 2 - W (ψ u) = ν₁ * ψ u + ν₂)
    (htune : β * (curveLength g - Ls) = ν₂) :
    facetingNormalVelocity α β Ls W ψ g = 0 :=
  funext fun s ↦ by
    rw [facetingNormalVelocity_eq_of_critical_firstIntegral hcp hfint s, htune]; simp

/-- Unrepaired equilibrium metric-variation expression
$\nu_1 \psi + \nu_2 + \beta(|\Gamma| - L_*)$. -/
noncomputable def paperFacetingMetricVar (ν₁ ν₂ β Ls : ℝ) (ψ g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ν₁ * ψ s + ν₂ + β * (curveLength g - Ls)

lemma paperFacetingMetricVar_def (ν₁ ν₂ β Ls : ℝ) (ψ g : ℝ → ℝ) (s : ℝ) :
    paperFacetingMetricVar ν₁ ν₂ β Ls ψ g s = ν₁ * ψ s + ν₂ + β * (curveLength g - Ls) := rfl

/-- Unrepaired equilibrium normal-velocity expression $-\nu_2 - \beta(|\Gamma| - L_*)$. -/
noncomputable def paperFacetingEqNormalVelocity (ν₂ β Ls : ℝ) (g : ℝ → ℝ) : ℝ :=
  -ν₂ - β * (curveLength g - Ls)

lemma paperFacetingEqNormalVelocity_def (ν₂ β Ls : ℝ) (g : ℝ → ℝ) :
    paperFacetingEqNormalVelocity ν₂ β Ls g = -ν₂ - β * (curveLength g - Ls) := rfl

/-- Smooth equal-depth double-well potential $W_\circ(\kappa) = \kappa^2(\kappa - 2\pi)^2 + 1$ with
global minima at $\kappa = 0$ and $\kappa = 2\pi$. -/
noncomputable def circleDoubleWell (κ : ℝ) : ℝ := κ ^ 2 * (κ - 2 * Real.pi) ^ 2 + 1

lemma circleDoubleWell_def (κ : ℝ) : circleDoubleWell κ = κ ^ 2 * (κ - 2 * Real.pi) ^ 2 + 1 := rfl

/-- On the admissible closed circle `unitPerimeterCircle` with smooth equal-depth double-well
potential `circleDoubleWell` and $(\alpha, \beta, L_*, \nu_1, \nu_2) = (1, 1, 0, 0, -1)$, the
circle solves $\alpha^2 \Delta_s \psi - W'(\psi) = 0$ and the first-integral identity, whereas both
`paperFacetingMetricVar` ($0 \ne 2$) and `paperFacetingEqNormalVelocity` ($0 \ne -4\pi$) disagree
with the true faceting variations at every point $s$. -/
theorem facetingCircleEquilibrium_ne_paper :
    let ψ := planarCurveCurv unitPerimeterCircle
    let g := planarCurveSpeed unitPerimeterCircle
    AdmissibleClosedPair ψ g ∧
    (∀ u, (1 : ℝ) ^ 2 * surfaceLaplacian g ψ u - deriv circleDoubleWell (ψ u) = 0) ∧
    (∀ u, (1 : ℝ) ^ 2 / 2 * surfaceGrad g ψ u ^ 2 - circleDoubleWell (ψ u) = 0 * ψ u + (-1)) ∧
    (∀ s, g s * (facetingIntrinsicGrad 1 1 0 circleDoubleWell ψ g).2 s ≠
      paperFacetingMetricVar 0 (-1) 1 0 ψ g s) ∧
    (∀ s, facetingNormalVelocity 1 1 0 circleDoubleWell ψ g s ≠
      paperFacetingEqNormalVelocity (-1) 1 0 g) := by
  intro ψ g
  have hψ : ψ = fun _ ↦ 2 * Real.pi := funext planarCurveCurv_unitPerimeterCircle
  have hg : g = fun _ ↦ 1 := funext planarCurveSpeed_unitPerimeterCircle
  have hdW : deriv circleDoubleWell (2 * Real.pi) = 0 :=
    (((((hasDerivAt_id' (2 * Real.pi)).pow 2).mul
      (((hasDerivAt_id' (2 * Real.pi)).sub_const (2 * Real.pi)).pow 2)).add
      (hasDerivAt_const (2 * Real.pi) (1 : ℝ))).congr_deriv (by simp)).deriv
  have hcp (u : ℝ) : (1 : ℝ) ^ 2 * surfaceLaplacian g ψ u - deriv circleDoubleWell (ψ u) = 0 := by
    rw [hψ, hg, surfaceLaplacian_const, hdW]; ring
  have hfint (u : ℝ) : (1 : ℝ) ^ 2 / 2 * surfaceGrad g ψ u ^ 2 - circleDoubleWell (ψ u) =
      0 * ψ u + (-1) := by
    rw [hψ, hg, surfaceGrad_const, circleDoubleWell_def]; ring
  have hlen : curveLength g = 1 := by rw [hg, curveLength_def]; simp
  refine ⟨by rw [hψ, hg]; exact admissibleClosedPair_unitPerimeterCircle, hcp, hfint,
    fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [facetingMetricVar_eq_of_firstIntegral (by rw [hg]; exact one_ne_zero) (hfint s),
      paperFacetingMetricVar_def, hlen]; norm_num
  · rw [facetingNormalVelocity_eq_of_critical_firstIntegral hcp hfint s,
      paperFacetingEqNormalVelocity_def, hlen, hψ]; linarith [Real.two_pi_pos]

/-! ### 3. Smooth modified heteroclinic front profile and Allen–Cahn witness -/

/-- Smooth monotone modified front profile agreeing with the heteroclinic $\psi_h$ on
$|s| < \alpha \ell$, vanishing on $(-\infty, -2\alpha \ell]$, and equal to $\kappa_*$ on
$[2\alpha \ell, \infty)$. -/
structure ModifiedFrontProfile (α ℓ κs : ℝ) (ψh ψtilde : ℝ → ℝ) : Prop where
  /-- $C^\infty$ regularity on $\mathbb{R}$. -/
  smooth : ContDiff ℝ ∞ ψtilde
  /-- Exact agreement with $\psi_h$ on the core $|s| < \alpha \ell$. -/
  eq_core : ∀ s, |s| < α * ℓ → ψtilde s = ψh s
  /-- Exact vanishing to the left of $-2\alpha \ell$. -/
  eq_zero_left : ∀ s, s ≤ -(2 * α * ℓ) → ψtilde s = 0
  /-- Exact saturation at $\kappa_*$ to the right of $2\alpha \ell$. -/
  eq_const_right : ∀ s, 2 * α * ℓ ≤ s → ψtilde s = κs
  /-- Global monotonicity across the core and transition collars. -/
  monotone : Monotone ψtilde

/-- Explicit $C^\infty$ monotone cutoff modification of a heteroclinic front $\psi_h$ constructed
via `Real.smoothTransition` on the collars $[-2\alpha\ell, -\alpha\ell]$ and
$[\alpha\ell, 2\alpha\ell]$. -/
noncomputable def cutoffFrontProfile (α ℓ κs : ℝ) (ψh : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s + 2 * α * ℓ) / (α * ℓ)) * ψh s +
    Real.smoothTransition ((s - α * ℓ) / (α * ℓ)) * (κs - ψh s)

lemma cutoffFrontProfile_def (α ℓ κs : ℝ) (ψh : ℝ → ℝ) (s : ℝ) :
    cutoffFrontProfile α ℓ κs ψh s =
      Real.smoothTransition ((s + 2 * α * ℓ) / (α * ℓ)) * ψh s +
        Real.smoothTransition ((s - α * ℓ) / (α * ℓ)) * (κs - ψh s) := rfl

/-- For any smooth monotone profile $\psi_h$ taking values in $[0, \kappa_*]$ with $\alpha > 0$ and
$\ell > 0$, `cutoffFrontProfile` satisfies all axioms of `ModifiedFrontProfile`. -/
theorem modifiedFrontProfile_cutoffFrontProfile {α ℓ κs : ℝ} {ψh : ℝ → ℝ}
    (hα : 0 < α) (hℓ : 0 < ℓ) (hψ_cd : ContDiff ℝ ∞ ψh) (hψ_mono : Monotone ψh)
    (hψ_bounds : ∀ s, 0 ≤ ψh s ∧ ψh s ≤ κs) :
    ModifiedFrontProfile α ℓ κs ψh (cutoffFrontProfile α ℓ κs ψh) := by
  have hL : 0 < α * ℓ := mul_pos hα hℓ
  let χL : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s + 2 * α * ℓ) / (α * ℓ))
  let χR : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - α * ℓ) / (α * ℓ))
  have hχL_cd : ContDiff ℝ ∞ χL :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const (α * ℓ))
  have hχR_cd : ContDiff ℝ ∞ χR :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (α * ℓ))
  have hχL_mono : Monotone χL := fun _ _ h ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hL.le)
  have hχR_mono : Monotone χR := fun _ _ h ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hL.le)
  have hχL_one {s : ℝ} (hs : -(α * ℓ) ≤ s) : χL s = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hL).mpr (by linarith))
  have hχR_zero {s : ℝ} (hs : s ≤ α * ℓ) : χR s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  have hmono_left {a b : ℝ} (hab : a ≤ b) (hb : b ≤ α * ℓ) :
      cutoffFrontProfile α ℓ κs ψh a ≤ cutoffFrontProfile α ℓ κs ψh b := by
    change χL a * ψh a + χR a * (κs - ψh a) ≤ χL b * ψh b + χR b * (κs - ψh b)
    rw [hχR_zero (hab.trans hb), hχR_zero hb]; simp only [zero_mul, add_zero]
    exact mul_le_mul (hχL_mono hab) (hψ_mono hab) (hψ_bounds a).1 (Real.smoothTransition.nonneg _)
  have hmono_right {a b : ℝ} (ha : -(α * ℓ) ≤ a) (hab : a ≤ b) :
      cutoffFrontProfile α ℓ κs ψh a ≤ cutoffFrontProfile α ℓ κs ψh b := by
    change χL a * ψh a + χR a * (κs - ψh a) ≤ χL b * ψh b + χR b * (κs - ψh b)
    rw [hχL_one ha, hχL_one (ha.trans hab)]
    have hprod : (1 - χR b) * (κs - ψh b) ≤ (1 - χR a) * (κs - ψh a) :=
      mul_le_mul (by linarith [hχR_mono hab]) (by linarith [hψ_mono hab])
        (by linarith [(hψ_bounds b).2])
        (by linarith [Real.smoothTransition.le_one ((a - α * ℓ) / (α * ℓ))])
    linarith
  refine ⟨(hχL_cd.mul hψ_cd).add (hχR_cd.mul (contDiff_const.sub hψ_cd)), ?_, ?_, ?_, ?_⟩
  · intro s hs; have habs := abs_lt.mp hs
    change χL s * ψh s + χR s * (κs - ψh s) = ψh s
    rw [hχL_one habs.1.le, hχR_zero habs.2.le]; ring
  · intro s hs; change χL s * ψh s + χR s * (κs - ψh s) = 0
    have hL0 : χL s = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
    rw [hL0, hχR_zero (by linarith)]; ring
  · intro s hs; change χL s * ψh s + χR s * (κs - ψh s) = κs
    have hR1 : χR s = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hL).mpr (by linarith))
    rw [hχL_one (by linarith), hR1]; ring
  · intro a b hab
    by_cases hb : b ≤ α * ℓ
    · exact hmono_left hab hb
    · by_cases ha : -(α * ℓ) ≤ a
      · exact hmono_right ha hab
      · exact (hmono_left (a := a) (b := 0) (by linarith) hL.le).trans
          (hmono_right (a := 0) (b := b) (by linarith) (by linarith))

/-- Equal-depth quartic Allen–Cahn double-well potential
$W_{\mathrm{AC}}(\kappa) = \frac{1}{2}\kappa^2(\kappa_* - \kappa)^2$ with minima at $0$ and
$\kappa_*$. -/
noncomputable def allenCahnDoubleWell (κs κ : ℝ) : ℝ := κ ^ 2 * (κs - κ) ^ 2 / 2

lemma allenCahnDoubleWell_def (κs κ : ℝ) :
    allenCahnDoubleWell κs κ = κ ^ 2 * (κs - κ) ^ 2 / 2 := rfl

lemma contDiff_allenCahnDoubleWell {n : WithTop ℕ∞} (κs : ℝ) :
    ContDiff ℝ n (allenCahnDoubleWell κs) :=
  ((contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)).div_const 2

lemma deriv_allenCahnDoubleWell (κs x : ℝ) :
    deriv (allenCahnDoubleWell κs) x = x * (κs - x) * (κs - 2 * x) :=
  (((((hasDerivAt_id' x).pow 2).mul
    ((hasDerivAt_const x κs |>.sub (hasDerivAt_id' x)).pow 2)).div_const 2).congr_deriv
    (by simp; ring)).deriv

/-- Exact monotone logistic heteroclinic front
$\psi_h(s) = \kappa_* \bigl(1 + \exp(-\kappa_* g_0 s / \alpha)\bigr)^{-1}$ connecting $0$ to
$\kappa_*$ for `allenCahnDoubleWell` at constant speed $g_0$. -/
noncomputable def allenCahnHeteroclinic (α g₀ κs s : ℝ) : ℝ :=
  κs / (1 + Real.exp (-(κs * g₀ / α * s)))

lemma allenCahnHeteroclinic_def (α g₀ κs s : ℝ) :
    allenCahnHeteroclinic α g₀ κs s = κs / (1 + Real.exp (-(κs * g₀ / α * s))) := rfl

lemma contDiff_allenCahnHeteroclinic {n : WithTop ℕ∞} (α g₀ κs : ℝ) :
    ContDiff ℝ n (allenCahnHeteroclinic α g₀ κs) :=
  contDiff_const.div (contDiff_const.add
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)) fun _ ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le).ne'

lemma allenCahnHeteroclinic_bounds {α g₀ κs : ℝ} (hκs : 0 ≤ κs) (s : ℝ) :
    0 ≤ allenCahnHeteroclinic α g₀ κs s ∧ allenCahnHeteroclinic α g₀ κs s ≤ κs :=
  ⟨div_nonneg hκs (add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le).le,
   div_le_self hκs (by linarith [Real.exp_pos (-(κs * g₀ / α * s))])⟩

lemma allenCahnHeteroclinic_neg (α g₀ κs s : ℝ) :
    allenCahnHeteroclinic α g₀ κs (-s) = κs - allenCahnHeteroclinic α g₀ κs s := by
  dsimp [allenCahnHeteroclinic]
  have h1 : 0 < 1 + Real.exp (-(κs * g₀ / α * -s)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le
  have h2 : 0 < 1 + Real.exp (-(κs * g₀ / α * s)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le
  have hexp : Real.exp (κs * g₀ * s / α) * Real.exp (-(κs * g₀ * s / α)) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp [h1.ne', h2.ne']
  linear_combination -κs * hexp

lemma allenCahnHeteroclinic_le_exp {α g₀ κs : ℝ} (hκs : 0 ≤ κs) (s : ℝ) :
    allenCahnHeteroclinic α g₀ κs s ≤ κs * Real.exp (κs * g₀ / α * s) := by
  dsimp [allenCahnHeteroclinic]
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le)]
  have hexp : Real.exp (κs * g₀ / α * s) * Real.exp (-(κs * g₀ / α * s)) = 1 := by
    rw [← Real.exp_add]; simp
  have hnn : 0 ≤ κs * Real.exp (κs * g₀ / α * s) := mul_nonneg hκs (Real.exp_pos _).le
  calc κs ≤ κs + κs * Real.exp (κs * g₀ / α * s) := le_add_of_nonneg_right hnn
    _ = κs * Real.exp (κs * g₀ / α * s) * (1 + Real.exp (-(κs * g₀ / α * s))) := by
          rw [mul_assoc, mul_add, mul_one, hexp]; ring

lemma hasDerivAt_allenCahnHeteroclinic {α g₀ κs : ℝ} (hα : α ≠ 0) (s : ℝ) :
    let ψh := allenCahnHeteroclinic α g₀ κs
    HasDerivAt ψh (g₀ / α * ψh s * (κs - ψh s)) s := by
  intro ψh
  have hden_pos : 0 < 1 + Real.exp (-(κs * g₀ / α * s)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le
  have hdE : HasDerivAt (fun u ↦ 1 + Real.exp (-(κs * g₀ / α * u)))
      (-(κs * g₀ / α) * Real.exp (-(κs * g₀ / α * s))) s :=
    ((hasDerivAt_const s (1 : ℝ)).add ((Real.hasDerivAt_exp _).comp s
      (((hasDerivAt_id' s).const_mul (κs * g₀ / α)).neg))).congr_deriv (by simp; ring)
  refine ((hasDerivAt_const s κs).div hdE hden_pos.ne').congr_deriv ?_
  have hne := hden_pos.ne'
  dsimp [ψh, allenCahnHeteroclinic]; field_simp [hne, hα]; ring

lemma surfaceGrad_allenCahnHeteroclinic {α g₀ κs : ℝ} (hα : α ≠ 0) (hg₀ : g₀ ≠ 0) (s : ℝ) :
    let ψh := allenCahnHeteroclinic α g₀ κs
    surfaceGrad (fun _ ↦ g₀) ψh s = α⁻¹ * ψh s * (κs - ψh s) := by
  intro ψh
  rw [surfaceGrad_real_apply, (hasDerivAt_allenCahnHeteroclinic hα s).deriv]
  dsimp [ψh]; field_simp [hg₀, hα]

lemma surfaceLaplacian_allenCahnHeteroclinic {α g₀ κs : ℝ} (hα : α ≠ 0) (hg₀ : g₀ ≠ 0) (s : ℝ) :
    let ψh := allenCahnHeteroclinic α g₀ κs
    surfaceLaplacian (fun _ ↦ g₀) ψh s =
      (α ^ 2)⁻¹ * ψh s * (κs - ψh s) * (κs - 2 * ψh s) := by
  intro ψh
  have hdψ := hasDerivAt_allenCahnHeteroclinic (g₀ := g₀) (κs := κs) hα s
  have hd2 : HasDerivAt (fun u ↦ α⁻¹ * ψh u * (κs - ψh u))
      (α⁻¹ * (g₀ / α * ψh s * (κs - ψh s)) * (κs - 2 * ψh s)) s :=
    ((hdψ.const_mul α⁻¹).mul ((hasDerivAt_const s κs).sub hdψ)).congr_deriv (by simp; ring)
  rw [surfaceLaplacian_def, funext (surfaceGrad_allenCahnHeteroclinic hα hg₀),
    surfaceGrad_real_apply, hd2.deriv]
  dsimp [ψh]; field_simp [hg₀, hα]

/-- `allenCahnHeteroclinic` solves the $\nu_1 = \nu_2 = 0$ heteroclinic ODE and first integral for
`allenCahnDoubleWell`, and its `cutoffFrontProfile` instantiates `ModifiedFrontProfile`. -/
theorem modifiedFrontProfile_allenCahn {α ℓ g₀ κs : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) (hg₀ : 0 < g₀)
    (hκs : 0 ≤ κs) :
    let W := allenCahnDoubleWell κs
    let ψh := allenCahnHeteroclinic α g₀ κs
    let g : ℝ → ℝ := fun _ ↦ g₀
    W 0 = 0 ∧ W κs = 0 ∧ deriv W 0 = 0 ∧ deriv W κs = 0 ∧ (∀ u, W (κs - u) = W u) ∧
    (∀ s, α ^ 2 * surfaceLaplacian g ψh s - deriv W (ψh s) = 0) ∧
    (∀ s, α ^ 2 / 2 * surfaceGrad g ψh s ^ 2 - W (ψh s) = 0) ∧
    ModifiedFrontProfile α ℓ κs ψh (cutoffFrontProfile α ℓ κs ψh) := by
  intro W ψh g
  have hψ_mono : Monotone ψh := fun a b hab ↦ by
    dsimp [ψh, allenCahnHeteroclinic]
    have hc : 0 ≤ κs * g₀ / α := div_nonneg (mul_nonneg hκs hg₀.le) hα.le
    have hexp : Real.exp (-(κs * g₀ / α * b)) ≤ Real.exp (-(κs * g₀ / α * a)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact div_le_div_of_nonneg_left hκs
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le) (by linarith)
  refine ⟨by simp [W, allenCahnDoubleWell], by simp [W, allenCahnDoubleWell],
    by rw [deriv_allenCahnDoubleWell]; ring, by rw [deriv_allenCahnDoubleWell]; ring,
    fun u ↦ by dsimp [W, allenCahnDoubleWell]; ring,
    fun s ↦ by
      rw [surfaceLaplacian_allenCahnHeteroclinic hα.ne' hg₀.ne' s, deriv_allenCahnDoubleWell]
      field_simp [hα.ne']; ring,
    fun s ↦ by
      rw [surfaceGrad_allenCahnHeteroclinic hα.ne' hg₀.ne' s]
      dsimp [W, allenCahnDoubleWell]; field_simp [hα.ne']; ring,
    modifiedFrontProfile_cutoffFrontProfile hα hℓ (contDiff_allenCahnHeteroclinic α g₀ κs)
      hψ_mono (allenCahnHeteroclinic_bounds hκs)⟩

end Papers.arxiv_2501_15342

