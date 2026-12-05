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

public import Papers.arxiv_2501_15342.LocalEnergyAndFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# First-Order Energies, Intrinsic Hessian, Geometric Mobility, and Translational Kernel

First-order local intrinsic energies, intrinsic variational gradients, normal velocities, the
self-adjoint intrinsic Hessian $\nabla_{\mathrm{I}}^2 \mathcal{E}$, the positive-semidefinite
geometric mobility operator $\mathcal{M}\mathcal{M}^\dagger$, and the equilibrium translational
kernel for closed planar curves in `arXiv:2501.15342v1` (*Quasisteady patterns in interfaces:
Folding and Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized under standard
Lean axioms.

## Main declarations

- `liftFirstOrderDensity`, `firstOrderEnergy`, `firstOrderIntrinsicGrad`,
  `firstOrderNormalVelocity`, `firstOrderNormalVelocity_canhamHelfrich`: first-order energy
  functional, intrinsic gradient, normal velocity, and Canham–Helfrich / Willmore specialization.
- `firstOrderLinKappa`, `firstOrderLinMetric`, `firstOrderLinMetricAdj`, `firstOrderHessian`:
  block operators $\mathrm{L}_0, \mathrm{K}_0, \mathrm{K}_0^\dagger$ and self-adjoint intrinsic
  Hessian $\nabla_{\mathrm{I}}^2 \mathcal{E}$.
- `firstOrderSecondVar_eq_surfacePairInner_hessian`, `hasDerivAt_deriv_firstOrderEnergy`,
  `surfacePairInner_firstOrderHessian_symm`: exact second variation and $L^2(\mathbb{S},
  \mathrm{d}\sigma)$ self-adjointness of `firstOrderHessian`.
- `intrinsicMobilityOp`, `intrinsicMobilityOp_eq`, `surfacePairInner_intrinsicMobilityOp_symm`,
  `surfacePairInner_intrinsicMobilityOp_nonneg`, `paperMobilityEntry22`,
  `intrinsicMobilityOp_snd_ne_paperMobilityEntry22`: geometric mobility operator
  $\mathcal{M}\mathcal{M}^\dagger$, its $2 \times 2$ block representation, symmetry, and
  non-negativity.
- `firstOrderLinearizedFlow`, `firstOrderHessian_surfaceGrad_eq_zero`,
  `firstOrderLinearizedFlow_surfaceGrad_eq_zero`: equilibrium linearized flow and vanishing on the
  reparameterization generator $(\nabla_s \kappa, 0)^T$.

## Source correspondence

Section 3.5 (`IA.tex:691-789`: `\eqref{e:FoE_IG}`, `\eqref{e:LIE_NV}`, `\eqref{e:NV-CH}`,
`\eqref{e:cF-Hessian}`, `\eqref{e:FOE-Hessian_2}`, `\eqref{e:FOE-Lin}`, `\eqref{e:Hessian_Kernel}`).

## Formalization Notes

In `arXiv:2501.15342v1` (`IA.tex:773`), the displayed $(2, 2)$ entry of
$\mathcal{M}\mathcal{M}^\dagger W$ writes $g^2\kappa^2 W_2 - g \nabla_s(W_2 \nabla_s g)$ instead of
$g^2\kappa^2 W_2 - g \Delta_s(g W_2)$, proven on `unitPerimeterCircle` in
`intrinsicMobilityOp_snd_ne_paperMobilityEntry22`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)

/-! ### Internal helpers -/

private lemma integral_sub_eq_zero' {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : (∫ s in (0 : ℝ)..1, (f₁ s - f₂ s)) = 0) :
    (∫ s in (0 : ℝ)..1, f₁ s) = ∫ s in (0 : ℝ)..1, f₂ s := by
  rwa [intervalIntegral.integral_sub (hf₁.intervalIntegrable 0 1) (hf₂.intervalIntegrable 0 1),
    sub_eq_zero] at h

private lemma contDiff_periodic_extrinsicToIntrinsicAdj {κ g : ℝ → ℝ} {U : PairFn}
    (hκ : ContDiff ℝ 3 κ) (hg : ContDiff ℝ 3 g) (hκ_per : Periodic κ 1) (hg_per : Periodic g 1)
    (hg_ne : ∀ s, g s ≠ 0) (hU1 : ContDiff ℝ 4 U.1) (hU1p : Periodic U.1 1)
    (hU2 : ContDiff ℝ 2 U.2) (hU2p : Periodic U.2 1) :
    ContDiff ℝ 2 (extrinsicToIntrinsicAdj κ g U).1 ∧
    Periodic (extrinsicToIntrinsicAdj κ g U).1 1 ∧
    ContDiff ℝ 1 (extrinsicToIntrinsicAdj κ g U).2 ∧
    Periodic (extrinsicToIntrinsicAdj κ g U).2 1 := by
  have hprod_per : Periodic (fun u ↦ g u * U.2 u) 1 := fun u ↦ by simp [hg_per u, hU2p u]
  refine ⟨((contDiff_surfaceLaplacian_of hg (by norm_num) hg_ne hU1 (by norm_num)).neg.sub
      (((hκ.of_le (by norm_num)).pow 2).mul (hU1.of_le (by norm_num)))).add
      (((hg.of_le (by norm_num)).mul (hκ.of_le (by norm_num))).mul hU2),
    fun s ↦ by simp only [extrinsicToIntrinsicAdj_fst_apply, surfaceHelmholtz_def,
      periodic_surfaceLaplacian hg_per hU1p s, hκ_per s, hU1p s, hg_per s, hU2p s],
    ((contDiff_surfaceGrad_of hg (by norm_num) hg_ne hκ (by norm_num)).mul
      (hU1.of_le (by norm_num))).sub
      (contDiff_surfaceGrad_of hg (by norm_num) hg_ne ((hg.of_le (by norm_num)).mul hU2)
        (by norm_num)),
    fun s ↦ by simp only [extrinsicToIntrinsicAdj_snd_apply,
      periodic_surfaceGrad hg_per hκ_per s, hU1p s, periodic_surfaceGrad hg_per hprod_per s]⟩

/-! ### First-order energy, intrinsic gradient, and normal velocity -/

/-- Lift a first-order energy density $f(p, \kappa)$ to a second-order density
$(q, p, \kappa) \mapsto f(p, \kappa)$. -/
abbrev liftFirstOrderDensity (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ p k ↦ f p k

/-- First-order local intrinsic energy
$\mathcal{E}(\kappa, g) = \int_{\mathbb{S}} f(\nabla_s \kappa, \kappa)\,\mathrm{d}\sigma$. -/
noncomputable def firstOrderEnergy (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) : ℝ :=
  localIntrinsicEnergy (fun _ p k ↦ f p k) κ g

/-- Definitional unfolding of `firstOrderEnergy`. -/
lemma firstOrderEnergy_def (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) :
    firstOrderEnergy f κ g = localIntrinsicEnergy (fun _ p k ↦ f p k) κ g := rfl

private lemma contDiff_liftFO {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (densityUncurry2 f)) :
    ContDiff ℝ n (densityUncurry3 (liftFirstOrderDensity f)) :=
  hf.comp contDiff_snd

private lemma densityPartial_liftFO_two (f : ℝ → ℝ → ℝ) (q p k : ℝ) :
    densityPartial (liftFirstOrderDensity f) 2 q p k = 0 := by
  simp [liftFirstOrderDensity]

/-- First-order intrinsic variational gradient
$(-\nabla_s f_1 + f_0,\; g^{-1}(-f_1 \nabla_s \kappa + f))$. -/
noncomputable def firstOrderIntrinsicGrad (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) : PairFn :=
  let f₁ := fun s ↦ densityPartial (liftFirstOrderDensity f) 1 0 (surfaceGrad g κ s) (κ s)
  let f₀ := fun s ↦ densityPartial (liftFirstOrderDensity f) 0 0 (surfaceGrad g κ s) (κ s)
  (fun s ↦ -surfaceGrad g f₁ s + f₀ s,
   fun s ↦ (-f₁ s * surfaceGrad g κ s + f (surfaceGrad g κ s) (κ s)) / g s)

/-- Curvature component of `firstOrderIntrinsicGrad`. -/
@[simp, grind =] lemma firstOrderIntrinsicGrad_fst_apply (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) :
    (firstOrderIntrinsicGrad f κ g).1 s =
      -surfaceGrad g (fun u ↦ densityPartial (liftFirstOrderDensity f) 1 0 (surfaceGrad g κ u)
        (κ u)) s + densityPartial (liftFirstOrderDensity f) 0 0 (surfaceGrad g κ s) (κ s) := rfl

/-- Metric component of `firstOrderIntrinsicGrad`. -/
@[simp, grind =] lemma firstOrderIntrinsicGrad_snd_apply (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) :
    (firstOrderIntrinsicGrad f κ g).2 s =
      (-densityPartial (liftFirstOrderDensity f) 1 0 (surfaceGrad g κ s) (κ s) *
        surfaceGrad g κ s + f (surfaceGrad g κ s) (κ s)) / g s := rfl

/-- `firstOrderIntrinsicGrad` coincides with `localIntrinsicGrad` on `fun _ p k ↦ f p k`. -/
theorem firstOrderIntrinsicGrad_eq_localIntrinsicGrad (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) :
    firstOrderIntrinsicGrad f κ g = localIntrinsicGrad (fun _ p k ↦ f p k) κ g := by
  ext s
  · simp [firstOrderIntrinsicGrad_fst_apply, localIntrinsicGrad_fst_apply, liftFirstOrderDensity]
  · simp [firstOrderIntrinsicGrad_snd_apply, localIntrinsicGrad_snd_apply, liftFirstOrderDensity]

/-- Gradient-flow normal velocity for a first-order local intrinsic energy. -/
noncomputable def firstOrderNormalVelocity (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) : ℝ :=
  -surfaceHelmholtz κ g (firstOrderIntrinsicGrad f κ g).1 s -
    κ s * (-densityPartial (liftFirstOrderDensity f) 1 0 (surfaceGrad g κ s) (κ s) *
      surfaceGrad g κ s + f (surfaceGrad g κ s) (κ s))

/-- Definitional unfolding of `firstOrderNormalVelocity`. -/
lemma firstOrderNormalVelocity_def (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) :
    firstOrderNormalVelocity f κ g s = -surfaceHelmholtz κ g (firstOrderIntrinsicGrad f κ g).1 s -
      κ s * (-densityPartial (liftFirstOrderDensity f) 1 0 (surfaceGrad g κ s) (κ s) *
        surfaceGrad g κ s + f (surfaceGrad g κ s) (κ s)) := rfl

/-- `firstOrderNormalVelocity` coincides with `localGradNormalVelocity` on `fun _ p k ↦ f p k`. -/
theorem firstOrderNormalVelocity_eq_localGradNormalVelocity {f : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {s : ℝ}
    (hg_ne : g s ≠ 0) :
    firstOrderNormalVelocity f κ g s = localGradNormalVelocity (fun _ p k ↦ f p k) κ g s := by
  rw [localGradNormalVelocity_eq, ← firstOrderIntrinsicGrad_eq_localIntrinsicGrad,
    firstOrderNormalVelocity_def, firstOrderIntrinsicGrad_snd_apply]
  field_simp [hg_ne]

/-- Canham–Helfrich / Willmore normal velocity for $f(p, \kappa) = \frac{1}{2}\kappa^2 + \beta$. -/
theorem firstOrderNormalVelocity_canhamHelfrich (β : ℝ) (κ g : ℝ → ℝ) (s : ℝ) :
    firstOrderNormalVelocity (fun _ k ↦ k ^ 2 / 2 + β) κ g s =
      surfaceLaplacian g κ s + (κ s ^ 2 / 2 - β) * κ s := by
  have h1 (p k : ℝ) :
      densityPartial (liftFirstOrderDensity fun _ k ↦ k ^ 2 / 2 + β) 1 0 p k = 0 := by
    simp [densityPartial_one_apply, liftFirstOrderDensity]
  have h0 (p k : ℝ) :
      densityPartial (liftFirstOrderDensity fun _ k ↦ k ^ 2 / 2 + β) 0 0 p k = k :=
    (show HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + β) k k by
      convert (((hasDerivAt_id' k).pow 2).div_const 2).add (hasDerivAt_const k β) using 1
      ring).deriv
  have hgrad1 : (firstOrderIntrinsicGrad (fun _ k ↦ k ^ 2 / 2 + β) κ g).1 = κ := funext fun u ↦ by
    simp [firstOrderIntrinsicGrad_fst_apply, h1, h0]
  rw [firstOrderNormalVelocity_def, hgrad1, surfaceHelmholtz_def, h1]; ring

/-! ### Self-adjoint intrinsic Hessian and second variation -/

/-- $(1, 1)$ Hessian block operator $\mathrm{L}_0$ of a first-order energy. -/
noncomputable def firstOrderLinKappa (f : ℝ → ℝ → ℝ) (κ g w : ℝ → ℝ) (s : ℝ) : ℝ :=
  -surfaceGrad g (fun u ↦ densityPartial₂ (liftFirstOrderDensity f) 1 1 0
      (surfaceGrad g κ u) (κ u) * surfaceGrad g w u) s -
    surfaceGrad g (fun u ↦ densityPartial₂ (liftFirstOrderDensity f) 1 0 0
      (surfaceGrad g κ u) (κ u) * w u) s +
    densityPartial₂ (liftFirstOrderDensity f) 1 0 0 (surfaceGrad g κ s) (κ s) *
      surfaceGrad g w s +
    densityPartial₂ (liftFirstOrderDensity f) 0 0 0 (surfaceGrad g κ s) (κ s) * w s

/-- Definitional unfolding of `firstOrderLinKappa`. -/
lemma firstOrderLinKappa_def (f : ℝ → ℝ → ℝ) (κ g w : ℝ → ℝ) (s : ℝ) :
    firstOrderLinKappa f κ g w s =
      -surfaceGrad g (fun u ↦ densityPartial₂ (liftFirstOrderDensity f) 1 1 0
          (surfaceGrad g κ u) (κ u) * surfaceGrad g w u) s -
        surfaceGrad g (fun u ↦ densityPartial₂ (liftFirstOrderDensity f) 1 0 0
          (surfaceGrad g κ u) (κ u) * w u) s +
        densityPartial₂ (liftFirstOrderDensity f) 1 0 0 (surfaceGrad g κ s) (κ s) *
          surfaceGrad g w s +
        densityPartial₂ (liftFirstOrderDensity f) 0 0 0 (surfaceGrad g κ s) (κ s) * w s := rfl

/-- Linearization operator $\mathrm{K}_0$ of $g \partial_g \mathcal{E}$ with respect to $\kappa$. -/
noncomputable def firstOrderLinMetric (f : ℝ → ℝ → ℝ) (κ g w : ℝ → ℝ) (s : ℝ) : ℝ :=
  -densityPartial₂ (liftFirstOrderDensity f) 1 1 0 (surfaceGrad g κ s) (κ s) *
      surfaceGrad g κ s * surfaceGrad g w s -
    densityPartial₂ (liftFirstOrderDensity f) 1 0 0 (surfaceGrad g κ s) (κ s) *
      surfaceGrad g κ s * w s +
    densityPartial (liftFirstOrderDensity f) 0 0 (surfaceGrad g κ s) (κ s) * w s

/-- Definitional unfolding of `firstOrderLinMetric`. -/
lemma firstOrderLinMetric_def (f : ℝ → ℝ → ℝ) (κ g w : ℝ → ℝ) (s : ℝ) :
    firstOrderLinMetric f κ g w s =
      -densityPartial₂ (liftFirstOrderDensity f) 1 1 0 (surfaceGrad g κ s) (κ s) *
          surfaceGrad g κ s * surfaceGrad g w s -
        densityPartial₂ (liftFirstOrderDensity f) 1 0 0 (surfaceGrad g κ s) (κ s) *
          surfaceGrad g κ s * w s +
        densityPartial (liftFirstOrderDensity f) 0 0 (surfaceGrad g κ s) (κ s) * w s := rfl

/-- Formal $L^2(\mathbb{S}, \mathrm{d}\sigma)$ adjoint $\mathrm{K}_0^\dagger$ of $\mathrm{K}_0$. -/
noncomputable def firstOrderLinMetricAdj (f : ℝ → ℝ → ℝ) (κ g v : ℝ → ℝ) (s : ℝ) : ℝ :=
  surfaceGrad g (fun u ↦ densityPartial₂ (liftFirstOrderDensity f) 1 1 0
      (surfaceGrad g κ u) (κ u) * surfaceGrad g κ u * v u) s -
    densityPartial₂ (liftFirstOrderDensity f) 1 0 0 (surfaceGrad g κ s) (κ s) *
      surfaceGrad g κ s * v s +
    densityPartial (liftFirstOrderDensity f) 0 0 (surfaceGrad g κ s) (κ s) * v s

/-- Definitional unfolding of `firstOrderLinMetricAdj`. -/
lemma firstOrderLinMetricAdj_def (f : ℝ → ℝ → ℝ) (κ g v : ℝ → ℝ) (s : ℝ) :
    firstOrderLinMetricAdj f κ g v s =
      surfaceGrad g (fun u ↦ densityPartial₂ (liftFirstOrderDensity f) 1 1 0
          (surfaceGrad g κ u) (κ u) * surfaceGrad g κ u * v u) s -
        densityPartial₂ (liftFirstOrderDensity f) 1 0 0 (surfaceGrad g κ s) (κ s) *
          surfaceGrad g κ s * v s +
        densityPartial (liftFirstOrderDensity f) 0 0 (surfaceGrad g κ s) (κ s) * v s := rfl

/-- Self-adjoint intrinsic Hessian operator $\nabla_{\mathrm{I}}^2 \mathcal{E}$ for a first-order
energy. -/
noncomputable def firstOrderHessian (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (U : PairFn) : PairFn :=
  (fun s ↦ firstOrderLinKappa f κ g U.1 s +
      firstOrderLinMetricAdj f κ g (fun u ↦ U.2 u / g u) s,
   fun s ↦ firstOrderLinMetric f κ g U.1 s / g s +
      densityPartial₂ (liftFirstOrderDensity f) 1 1 0 (surfaceGrad g κ s) (κ s) *
        (surfaceGrad g κ s / g s) ^ 2 * U.2 s)

/-- First component of `firstOrderHessian`. -/
@[simp, grind =] lemma firstOrderHessian_fst_apply (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (U : PairFn)
    (s : ℝ) :
    (firstOrderHessian f κ g U).1 s =
      firstOrderLinKappa f κ g U.1 s + firstOrderLinMetricAdj f κ g (fun u ↦ U.2 u / g u) s := rfl

/-- Second component of `firstOrderHessian`. -/
@[simp, grind =] lemma firstOrderHessian_snd_apply (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (U : PairFn)
    (s : ℝ) :
    (firstOrderHessian f κ g U).2 s =
      firstOrderLinMetric f κ g U.1 s / g s +
        densityPartial₂ (liftFirstOrderDensity f) 1 1 0 (surfaceGrad g κ s) (κ s) *
          (surfaceGrad g κ s / g s) ^ 2 * U.2 s := rfl

private lemma surfacePairInner_firstOrderHessian_eq {f : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {U₁ W₁ : PairFn}
    (hf : ContDiff ℝ 3 (densityUncurry2 f)) (hκ : ContDiff ℝ 3 κ) (hg : ContDiff ℝ 2 g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hU₁κ : ContDiff ℝ 2 U₁.1) (hU₁κ_per : Periodic U₁.1 1)
    (hU₁g : ContDiff ℝ 1 U₁.2) (hU₁g_per : Periodic U₁.2 1)
    (hW₁κ : ContDiff ℝ 2 W₁.1) (hW₁κ_per : Periodic W₁.1 1)
    (hW₁g : ContDiff ℝ 1 W₁.2) :
    surfacePairInner g (firstOrderHessian f κ g U₁) W₁ =
      surfaceIntegral g (fun s ↦
        let F := liftFirstOrderDensity f; let p := surfaceGrad g κ
        densityPartial₂ F 1 1 0 (p s) (κ s) *
          (surfaceGrad g U₁.1 s - U₁.2 s / g s * p s) *
          (surfaceGrad g W₁.1 s - W₁.2 s / g s * p s) +
        densityPartial₂ F 1 0 0 (p s) (κ s) *
          ((surfaceGrad g U₁.1 s - U₁.2 s / g s * p s) * W₁.1 s +
            (surfaceGrad g W₁.1 s - W₁.2 s / g s * p s) * U₁.1 s) +
        densityPartial₂ F 0 0 0 (p s) (κ s) * U₁.1 s * W₁.1 s +
        densityPartial F 0 0 (p s) (κ s) *
          (U₁.1 s * (W₁.2 s / g s) + W₁.1 s * (U₁.2 s / g s))) := by
  let F := liftFirstOrderDensity f; let p := surfaceGrad g κ
  have hF : ContDiff ℝ 3 (densityUncurry3 F) := contDiff_liftFO hf
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hp : ContDiff ℝ 1 p := contDiff_surfaceGrad_of hg1 le_rfl hg_ne hκ (by norm_num)
  have hp_per : Periodic p 1 := periodic_surfaceGrad hg_per hκ_per
  have hX : ContDiff ℝ 1 (fun s ↦ ((0 : ℝ), p s, κ s)) :=
    contDiff_const.prodMk (hp.prodMk (hκ.of_le (by norm_num)))
  let f₁₁ := fun s ↦ densityPartial₂ F 1 1 0 (p s) (κ s)
  let f₁₀ := fun s ↦ densityPartial₂ F 1 0 0 (p s) (κ s)
  let f₀₀ := fun s ↦ densityPartial₂ F 0 0 0 (p s) (κ s)
  let f₀ := fun s ↦ densityPartial F 0 0 (p s) (κ s)
  have hF₁ := contDiff_densityPartial (n := 2) hF (by norm_num) 1
  have hF₀ := contDiff_densityPartial (n := 2) hF (by norm_num) 0
  have hf₁₁ : ContDiff ℝ 1 f₁₁ := (contDiff_densityPartial (n := 1) hF₁ (by norm_num) 1).comp hX
  have hf₁₀ : ContDiff ℝ 1 f₁₀ := (contDiff_densityPartial (n := 1) hF₁ (by norm_num) 0).comp hX
  have hf₀₀ : ContDiff ℝ 1 f₀₀ := (contDiff_densityPartial (n := 1) hF₀ (by norm_num) 0).comp hX
  have hf₀ : ContDiff ℝ 1 f₀ := (hF₀.of_le (by norm_num)).comp hX
  have hf₁₁_per : Periodic f₁₁ 1 := fun s ↦ by dsimp only [f₁₁]; rw [hp_per s, hκ_per s]
  have hf₁₀_per : Periodic f₁₀ 1 := fun s ↦ by dsimp only [f₁₀]; rw [hp_per s, hκ_per s]
  have hGU1 : ContDiff ℝ 1 (surfaceGrad g U₁.1) :=
    contDiff_surfaceGrad_of hg1 le_rfl hg_ne hU₁κ (by norm_num)
  have hGW1 : ContDiff ℝ 1 (surfaceGrad g W₁.1) :=
    contDiff_surfaceGrad_of hg1 le_rfl hg_ne hW₁κ (by norm_num)
  have hGU1_per : Periodic (surfaceGrad g U₁.1) 1 := periodic_surfaceGrad hg_per hU₁κ_per
  have hA : ContDiff ℝ 1 (fun u ↦ f₁₁ u * surfaceGrad g U₁.1 u) := hf₁₁.mul hGU1
  have hB : ContDiff ℝ 1 (fun u ↦ f₁₀ u * U₁.1 u) := hf₁₀.mul (hU₁κ.of_le (by norm_num))
  have hC : ContDiff ℝ 1 (fun u ↦ f₁₁ u * p u * (U₁.2 u / g u)) :=
    (hf₁₁.mul hp).mul (hU₁g.div hg1 hg_ne)
  have ibpA := integral_ibp_surfaceGrad_eq_zero (hg1.of_le (by norm_num)) hg_ne hA
    (hW₁κ.of_le (by norm_num)) (fun u ↦ by simp [hf₁₁_per u, hGU1_per u]) hW₁κ_per
  have ibpB := integral_ibp_surfaceGrad_eq_zero (hg1.of_le (by norm_num)) hg_ne hB
    (hW₁κ.of_le (by norm_num)) (fun u ↦ by simp [hf₁₀_per u, hU₁κ_per u]) hW₁κ_per
  have ibpC := integral_ibp_surfaceGrad_eq_zero (hg1.of_le (by norm_num)) hg_ne hC
    (hW₁κ.of_le (by norm_num)) (fun u ↦ by simp [hf₁₁_per u, hp_per u, hU₁g_per u, hg_per u])
    hW₁κ_per
  have cGA := (contDiff_surfaceGrad_of (n := 0) hg1 (by norm_num) hg_ne hA (by norm_num)).continuous
  have cGB := (contDiff_surfaceGrad_of (n := 0) hg1 (by norm_num) hg_ne hB (by norm_num)).continuous
  have cGC := (contDiff_surfaceGrad_of (n := 0) hg1 (by norm_num) hg_ne hC (by norm_num)).continuous
  have hgc := hg.continuous; have hpc := hp.continuous
  have hGU1c := hGU1.continuous; have hGW1c := hGW1.continuous
  have hf₁₁c := hf₁₁.continuous; have hf₁₀c := hf₁₀.continuous
  have hf₀₀c := hf₀₀.continuous; have hf₀c := hf₀.continuous
  have hU1c := hU₁κ.continuous; have hU2c := hU₁g.continuous
  have hW1c := hW₁κ.continuous; have hW2c := hW₁g.continuous
  have ci {φ : ℝ → ℝ} (hφ : Continuous φ) : IntervalIntegrable φ volume 0 1 :=
    hφ.intervalIntegrable 0 1
  simp only [surfaceIntegral_def, surfacePairInner_def, smul_eq_mul, firstOrderHessian_fst_apply,
    firstOrderHessian_snd_apply, firstOrderLinKappa_def, firstOrderLinMetric_def,
    firstOrderLinMetricAdj_def]
  change (∫ s in (0 : ℝ)..1, ((-surfaceGrad g (fun u ↦ f₁₁ u * surfaceGrad g U₁.1 u) s -
      surfaceGrad g (fun u ↦ f₁₀ u * U₁.1 u) s + f₁₀ s * surfaceGrad g U₁.1 s + f₀₀ s * U₁.1 s +
      (surfaceGrad g (fun u ↦ f₁₁ u * p u * (U₁.2 u / g u)) s -
        f₁₀ s * p s * (U₁.2 s / g s) + f₀ s * (U₁.2 s / g s))) * W₁.1 s +
      ((-f₁₁ s * p s * surfaceGrad g U₁.1 s - f₁₀ s * p s * U₁.1 s + f₀ s * U₁.1 s) / g s +
        f₁₁ s * (p s / g s) ^ 2 * U₁.2 s) * W₁.2 s) * g s) =
    ∫ s in (0 : ℝ)..1, g s * (f₁₁ s * (surfaceGrad g U₁.1 s - U₁.2 s / g s * p s) *
        (surfaceGrad g W₁.1 s - W₁.2 s / g s * p s) +
      f₁₀ s * ((surfaceGrad g U₁.1 s - U₁.2 s / g s * p s) * W₁.1 s +
        (surfaceGrad g W₁.1 s - W₁.2 s / g s * p s) * U₁.1 s) +
      f₀₀ s * U₁.1 s * W₁.1 s + f₀ s * (U₁.1 s * (W₁.2 s / g s) + W₁.1 s * (U₁.2 s / g s)))
  refine integral_sub_eq_zero' (by fun_prop (disch := intro s; exact hg_ne s))
    (by fun_prop (disch := intro s; exact hg_ne s)) ?_
  have hdiff : (fun s ↦ (((-surfaceGrad g (fun u ↦ f₁₁ u * surfaceGrad g U₁.1 u) s -
      surfaceGrad g (fun u ↦ f₁₀ u * U₁.1 u) s + f₁₀ s * surfaceGrad g U₁.1 s + f₀₀ s * U₁.1 s +
      (surfaceGrad g (fun u ↦ f₁₁ u * p u * (U₁.2 u / g u)) s -
        f₁₀ s * p s * (U₁.2 s / g s) + f₀ s * (U₁.2 s / g s))) * W₁.1 s +
      ((-f₁₁ s * p s * surfaceGrad g U₁.1 s - f₁₀ s * p s * U₁.1 s + f₀ s * U₁.1 s) / g s +
        f₁₁ s * (p s / g s) ^ 2 * U₁.2 s) * W₁.2 s) * g s) -
      g s * (f₁₁ s * (surfaceGrad g U₁.1 s - U₁.2 s / g s * p s) *
          (surfaceGrad g W₁.1 s - W₁.2 s / g s * p s) +
        f₁₀ s * ((surfaceGrad g U₁.1 s - U₁.2 s / g s * p s) * W₁.1 s +
          (surfaceGrad g W₁.1 s - W₁.2 s / g s * p s) * U₁.1 s) +
        f₀₀ s * U₁.1 s * W₁.1 s + f₀ s * (U₁.1 s * (W₁.2 s / g s) + W₁.1 s * (U₁.2 s / g s)))) =
      fun s ↦ (surfaceGrad g (fun u ↦ f₁₁ u * p u * (U₁.2 u / g u)) s * W₁.1 s +
          (f₁₁ s * p s * (U₁.2 s / g s)) * surfaceGrad g W₁.1 s) * g s -
        (surfaceGrad g (fun u ↦ f₁₁ u * surfaceGrad g U₁.1 u) s * W₁.1 s +
          (f₁₁ s * surfaceGrad g U₁.1 s) * surfaceGrad g W₁.1 s) * g s -
        (surfaceGrad g (fun u ↦ f₁₀ u * U₁.1 u) s * W₁.1 s +
          (f₁₀ s * U₁.1 s) * surfaceGrad g W₁.1 s) * g s := by
    ext s; field_simp [hg_ne s]; ring
  rw [hdiff, intervalIntegral.integral_sub (ci (by fun_prop (disch := intro s; exact hg_ne s)))
      (ci (by fun_prop)),
    intervalIntegral.integral_sub (ci (by fun_prop (disch := intro s; exact hg_ne s)))
      (ci (by fun_prop))]
  linarith

/-- Exact quadratic second variation of a first-order energy equals the $L^2(\mathbb{S},
\mathrm{d}\sigma)$ pairing with `firstOrderHessian`. -/
theorem firstOrderSecondVar_eq_surfacePairInner_hessian {f : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    {U₁ : PairFn} (hf : ContDiff ℝ 3 (densityUncurry2 f)) (hκ : ContDiff ℝ 3 κ)
    (hg : ContDiff ℝ 2 g) (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hU₁κ : ContDiff ℝ 2 U₁.1) (hU₁κ_per : Periodic U₁.1 1)
    (hU₁g : ContDiff ℝ 1 U₁.2) (hU₁g_per : Periodic U₁.2 1) :
    localSecondVarQuad (fun _ p k ↦ f p k) κ g U₁ =
      surfaceIntegral g (fun s ↦
        densityPartial₂ (liftFirstOrderDensity f) 1 1 0 (surfaceGrad g κ s) (κ s) *
          (surfaceGrad g U₁.1 s - U₁.2 s / g s * surfaceGrad g κ s) ^ 2 +
        2 * densityPartial₂ (liftFirstOrderDensity f) 1 0 0 (surfaceGrad g κ s) (κ s) *
          (surfaceGrad g U₁.1 s - U₁.2 s / g s * surfaceGrad g κ s) * U₁.1 s +
        densityPartial₂ (liftFirstOrderDensity f) 0 0 0 (surfaceGrad g κ s) (κ s) * U₁.1 s ^ 2 +
        densityPartial (liftFirstOrderDensity f) 0 0 (surfaceGrad g κ s) (κ s) * U₁.1 s *
          (2 * U₁.2 s / g s)) ∧
      localSecondVarQuad (fun _ p k ↦ f p k) κ g U₁ =
        surfacePairInner g (firstOrderHessian f κ g U₁) U₁ := by
  let F := liftFirstOrderDensity f; let p := surfaceGrad g κ
  have hF : ContDiff ℝ 3 (densityUncurry3 F) := contDiff_liftFO hf
  have h01 (q p' k : ℝ) : densityPartial₂ F 0 1 q p' k = densityPartial₂ F 1 0 q p' k :=
    densityPartial₂_comm (hF.of_le (by norm_num)) 0 1 q p' k
  have h2j (j : Fin 3) (q p' k : ℝ) : densityPartial₂ F 2 j q p' k = 0 := by
    rw [densityPartial₂_def]
    have hzero : densityPartial F 2 = fun _ _ _ ↦ 0 := by
      ext q' p'' k'; exact densityPartial_liftFO_two f q' p'' k'
    rw [hzero]; fin_cases j <;> simp
  have hj2 (j : Fin 3) (q p' k : ℝ) : densityPartial₂ F j 2 q p' k = 0 := by
    rw [densityPartial₂_comm (hF.of_le (by norm_num)) j 2]; exact h2j j q p' k
  have hq_ind (i : Fin 3) (q p' k : ℝ) :
      densityPartial F i q p' k = densityPartial F i 0 p' k := by
    fin_cases i <;> simp [F, liftFirstOrderDensity]
  have hq2_ind (i j : Fin 3) (q p' k : ℝ) :
      densityPartial₂ F i j q p' k = densityPartial₂ F i j 0 p' k := by
    fin_cases i <;> fin_cases j <;> simp [densityPartial₂_def, F, liftFirstOrderDensity]
  have hsimp : localSecondVarQuad F κ g U₁ = surfaceIntegral g (fun s ↦
      densityPartial₂ F 1 1 0 (p s) (κ s) * (surfaceGrad g U₁.1 s - U₁.2 s / g s * p s) ^ 2 +
      2 * densityPartial₂ F 1 0 0 (p s) (κ s) * (surfaceGrad g U₁.1 s - U₁.2 s / g s * p s) *
        U₁.1 s +
      densityPartial₂ F 0 0 0 (p s) (κ s) * U₁.1 s ^ 2 +
      densityPartial F 0 0 (p s) (κ s) * U₁.1 s * (2 * U₁.2 s / g s)) := by
    rw [localSecondVarQuad_def, surfaceIntegral_def, surfaceIntegral_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [smul_eq_mul, Fin.sum_univ_three, h2j, hj2, h01, hq_ind, hq2_ind,
      curvGradVar₁_zero_apply, curvGradVar₁_one_apply, curvGradVar₂_zero_apply,
      curvGradVar₂_one_apply, p]
    have h20 : densityPartial F 2 0 (surfaceGrad g κ s) (κ s) = 0 :=
      densityPartial_liftFO_two f 0 (surfaceGrad g κ s) (κ s)
    rw [h20]; ring
  refine ⟨hsimp, ?_⟩
  rw [hsimp, surfacePairInner_firstOrderHessian_eq hf hκ hg hκ_per hg_per hg_ne
    hU₁κ hU₁κ_per hU₁g hU₁g_per hU₁κ hU₁κ_per hU₁g, surfaceIntegral_def, surfaceIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp only; ring

/-- Second variation of `firstOrderEnergy` along a linear perturbation path equals the pairing with
`firstOrderHessian`. -/
theorem hasDerivAt_deriv_firstOrderEnergy {f : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {U₁ : PairFn}
    (hf : ContDiff ℝ 3 (densityUncurry2 f)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hU₁κ : ContDiff ℝ 4 U₁.1) (hU₁κ_per : Periodic U₁.1 1)
    (hU₁g : ContDiff ℝ 3 U₁.2) (hU₁g_per : Periodic U₁.2 1) :
    HasDerivAt (fun δ ↦ deriv (fun τ ↦ firstOrderEnergy f (fun s ↦ κ s + τ * U₁.1 s)
        (fun s ↦ g s + τ * U₁.2 s)) δ)
      (surfacePairInner g (firstOrderHessian f κ g U₁) U₁) 0 := by
  have h2 := hasDerivAt_deriv_localIntrinsicEnergy (F := liftFirstOrderDensity f) (U₁ := U₁)
    (U₂ := (fun _ ↦ 0, fun _ ↦ 0)) (contDiff_liftFO hf) hκ hg hκ_per hg_per hg_ne hU₁κ hU₁g
    contDiff_const (fun _ ↦ rfl) contDiff_const (fun _ ↦ rfl)
  simp only [mul_zero, add_zero, surfacePairInner_def, zero_mul, intervalIntegral.integral_zero]
    at h2
  rw [← (firstOrderSecondVar_eq_surfacePairInner_hessian hf (hκ.of_le (by norm_num))
    (hg.of_le (by norm_num)) hκ_per hg_per hg_ne (hU₁κ.of_le (by norm_num)) hU₁κ_per
    (hU₁g.of_le (by norm_num)) hU₁g_per).2]
  exact h2

/-- $L^2(\mathbb{S}, \mathrm{d}\sigma)$ self-adjointness of `firstOrderHessian`. -/
theorem surfacePairInner_firstOrderHessian_symm {f : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {U₁ W₁ : PairFn}
    (hf : ContDiff ℝ 3 (densityUncurry2 f)) (hκ : ContDiff ℝ 3 κ) (hg : ContDiff ℝ 2 g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hU₁κ : ContDiff ℝ 2 U₁.1) (hU₁κ_per : Periodic U₁.1 1)
    (hU₁g : ContDiff ℝ 1 U₁.2) (hU₁g_per : Periodic U₁.2 1)
    (hW₁κ : ContDiff ℝ 2 W₁.1) (hW₁κ_per : Periodic W₁.1 1)
    (hW₁g : ContDiff ℝ 1 W₁.2) (hW₁g_per : Periodic W₁.2 1) :
    surfacePairInner g (firstOrderHessian f κ g U₁) W₁ =
      surfacePairInner g U₁ (firstOrderHessian f κ g W₁) := by
  rw [surfacePairInner_comm g U₁,
    surfacePairInner_firstOrderHessian_eq hf hκ hg hκ_per hg_per hg_ne hU₁κ hU₁κ_per hU₁g
      hU₁g_per hW₁κ hW₁κ_per hW₁g,
    surfacePairInner_firstOrderHessian_eq hf hκ hg hκ_per hg_per hg_ne hW₁κ hW₁κ_per hW₁g
      hW₁g_per hU₁κ hU₁κ_per hU₁g,
    surfaceIntegral_def, surfaceIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp only; ring

/-! ### Geometric mobility operator and equilibrium linearized flow -/

/-- Self-adjoint positive-semidefinite geometric mobility operator
$\mathcal{M}\mathcal{M}^\dagger(W)$. -/
noncomputable def intrinsicMobilityOp (κ g : ℝ → ℝ) (W : PairFn) : PairFn :=
  extrinsicToIntrinsic κ g (extrinsicToIntrinsicAdj κ g W)

/-- Definitional unfolding of `intrinsicMobilityOp`. -/
lemma intrinsicMobilityOp_def (κ g : ℝ → ℝ) (W : PairFn) :
    intrinsicMobilityOp κ g W = extrinsicToIntrinsic κ g (extrinsicToIntrinsicAdj κ g W) := rfl

/-- Unrepaired $(2, 2)$ entry $g^2\kappa^2 W_2 - g \nabla_s(W_2 \nabla_s g)$ of the mobility
operator. -/
noncomputable def paperMobilityEntry22 (κ g w : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * κ s ^ 2 * w s - g s * surfaceGrad g (fun u ↦ w u * surfaceGrad g g u) s

/-- Definitional unfolding of `paperMobilityEntry22`. -/
lemma paperMobilityEntry22_def (κ g w : ℝ → ℝ) (s : ℝ) : paperMobilityEntry22 κ g w s =
    g s ^ 2 * κ s ^ 2 * w s - g s * surfaceGrad g (fun u ↦ w u * surfaceGrad g g u) s := rfl

/-- Equilibrium linearized first-order flow operator
$\mathcal{L} U_1 = -\mathcal{M}\mathcal{M}^\dagger \nabla_{\mathrm{I}}^2 \mathcal{E} U_1$. -/
noncomputable def firstOrderLinearizedFlow (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (U₁ : PairFn) : PairFn :=
  let M := intrinsicMobilityOp κ g (firstOrderHessian f κ g U₁)
  (fun s ↦ -M.1 s, fun s ↦ -M.2 s)

/-- First component of `firstOrderLinearizedFlow`. -/
@[simp, grind =] lemma firstOrderLinearizedFlow_fst_apply (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ)
    (U₁ : PairFn) (s : ℝ) :
    (firstOrderLinearizedFlow f κ g U₁).1 s =
      -(intrinsicMobilityOp κ g (firstOrderHessian f κ g U₁)).1 s := rfl

/-- Second component of `firstOrderLinearizedFlow`. -/
@[simp, grind =] lemma firstOrderLinearizedFlow_snd_apply (f : ℝ → ℝ → ℝ) (κ g : ℝ → ℝ)
    (U₁ : PairFn) (s : ℝ) :
    (firstOrderLinearizedFlow f κ g U₁).2 s =
      -(intrinsicMobilityOp κ g (firstOrderHessian f κ g U₁)).2 s := rfl

/-- Explicit $2 \times 2$ block representation of $\mathcal{M}\mathcal{M}^\dagger W$, with $(2, 2)$
entry $g^2\kappa^2 W_2 - g \Delta_s(g W_2)$. -/
theorem intrinsicMobilityOp_eq {κ g : ℝ → ℝ} {W : PairFn}
    (hκ : ContDiff ℝ 2 κ) (hg : ContDiff ℝ 3 g) (hg_ne : ∀ s, g s ≠ 0)
    (hW1 : ContDiff ℝ 4 W.1) (hW2 : ContDiff ℝ 2 W.2) (s : ℝ) :
    (intrinsicMobilityOp κ g W).1 s =
      (surfaceHelmholtz κ g (surfaceHelmholtz κ g W.1) s + surfaceGrad g κ s ^ 2 * W.1 s) +
      (surfaceHelmholtz κ g (fun u ↦ g u * κ u * W.2 u) s -
        surfaceGrad g κ s * surfaceGrad g (fun u ↦ g u * W.2 u) s) ∧
    (intrinsicMobilityOp κ g W).2 s =
      (g s * κ s * surfaceHelmholtz κ g W.1 s +
        g s * surfaceGrad g (fun u ↦ surfaceGrad g κ u * W.1 u) s) +
      (g s ^ 2 * κ s ^ 2 * W.2 s - g s * surfaceLaplacian g (fun u ↦ g u * W.2 u) s) := by
  have h1 : ContDiff ℝ 2 (surfaceHelmholtz κ g W.1) :=
    (contDiff_surfaceLaplacian_of hg (by norm_num) hg_ne hW1 (by norm_num)).neg.sub
      ((hκ.pow 2).mul (hW1.of_le (by norm_num)))
  have h2 : ContDiff ℝ 2 (fun u ↦ g u * κ u * W.2 u) := ((hg.of_le (by norm_num)).mul hκ).mul hW2
  have h3 : ContDiff ℝ 1 (fun u ↦ surfaceGrad g κ u * W.1 u) :=
    (contDiff_surfaceGrad_of hg (by norm_num) hg_ne hκ (by norm_num)).mul (hW1.of_le (by norm_num))
  have h4 : ContDiff ℝ 1 (surfaceGrad g (fun u ↦ g u * W.2 u)) :=
    contDiff_surfaceGrad_of hg (by norm_num) hg_ne ((hg.of_le (by norm_num)).mul hW2) (by norm_num)
  constructor
  · rw [intrinsicMobilityOp_def, extrinsicToIntrinsic_fst_apply]
    change surfaceHelmholtz κ g (fun u ↦ surfaceHelmholtz κ g W.1 u + g u * κ u * W.2 u) s +
      surfaceGrad g κ s * (surfaceGrad g κ s * W.1 s - surfaceGrad g (fun u ↦ g u * W.2 u) s) = _
    rw [surfaceHelmholtz_add (hg.of_le (by norm_num)) hg_ne h1 h2 s]; ring
  · rw [intrinsicMobilityOp_def, extrinsicToIntrinsic_snd_apply]
    change g s * κ s * (surfaceHelmholtz κ g W.1 s + g s * κ s * W.2 s) +
      g s * surfaceGrad g (fun u ↦ surfaceGrad g κ u * W.1 u -
        surfaceGrad g (fun x ↦ g x * W.2 x) u) s = _
    rw [surfaceGrad_sub (h3.differentiable one_ne_zero s) (h4.differentiable one_ne_zero s) g,
      ← surfaceLaplacian_def]; ring

/-- Symmetry of $\mathcal{M}\mathcal{M}^\dagger$ in $L^2(\mathbb{S}, \mathrm{d}\sigma)$. -/
theorem surfacePairInner_intrinsicMobilityOp_symm {κ g : ℝ → ℝ} {W Z : PairFn}
    (hκ : ContDiff ℝ 3 κ) (hg : ContDiff ℝ 3 g) (hκ_per : Periodic κ 1) (hg_per : Periodic g 1)
    (hg_ne : ∀ s, g s ≠ 0) (hW1 : ContDiff ℝ 4 W.1) (hW1_per : Periodic W.1 1)
    (hW2 : ContDiff ℝ 2 W.2) (hW2_per : Periodic W.2 1)
    (hZ1 : ContDiff ℝ 4 Z.1) (hZ1_per : Periodic Z.1 1)
    (hZ2 : ContDiff ℝ 2 Z.2) (hZ2_per : Periodic Z.2 1) :
    surfacePairInner g (intrinsicMobilityOp κ g W) Z =
      surfacePairInner g W (intrinsicMobilityOp κ g Z) := by
  have hAW := contDiff_periodic_extrinsicToIntrinsicAdj hκ hg hκ_per hg_per hg_ne
    hW1 hW1_per hW2 hW2_per
  have hAZ := contDiff_periodic_extrinsicToIntrinsicAdj hκ hg hκ_per hg_per hg_ne
    hZ1 hZ1_per hZ2 hZ2_per
  have h1 := surfacePairInner_extrinsicToIntrinsic_eq (hκ.of_le (by norm_num))
    (hg.of_le (by norm_num)) hg_per hg_ne hAW.1 hAW.2.1 hAW.2.2.1 hAW.2.2.2
    (hZ1.of_le (by norm_num)) hZ1_per (hZ2.of_le (by norm_num)) hZ2_per
  have h2 := surfacePairInner_extrinsicToIntrinsic_eq (hκ.of_le (by norm_num))
    (hg.of_le (by norm_num)) hg_per hg_ne hAZ.1 hAZ.2.1 hAZ.2.2.1 hAZ.2.2.2
    (hW1.of_le (by norm_num)) hW1_per (hW2.of_le (by norm_num)) hW2_per
  rw [intrinsicMobilityOp_def, intrinsicMobilityOp_def, h1,
    surfacePairInner_comm g W, h2, surfacePairInner_comm]

/-- Non-negativity of $\mathcal{M}\mathcal{M}^\dagger$ in $L^2(\mathbb{S}, \mathrm{d}\sigma)$. -/
theorem surfacePairInner_intrinsicMobilityOp_nonneg {κ g : ℝ → ℝ} {W : PairFn}
    (hκ : ContDiff ℝ 3 κ) (hg : ContDiff ℝ 3 g) (hκ_per : Periodic κ 1) (hg_per : Periodic g 1)
    (hg_pos : ∀ s, 0 < g s) (hW1 : ContDiff ℝ 4 W.1) (hW1_per : Periodic W.1 1)
    (hW2 : ContDiff ℝ 2 W.2) (hW2_per : Periodic W.2 1) :
    surfacePairInner g (intrinsicMobilityOp κ g W) W =
      surfacePairInner g (extrinsicToIntrinsicAdj κ g W) (extrinsicToIntrinsicAdj κ g W) ∧
    0 ≤ surfacePairInner g (intrinsicMobilityOp κ g W) W := by
  have hg_ne (s : ℝ) : g s ≠ 0 := (hg_pos s).ne'
  have hAW := contDiff_periodic_extrinsicToIntrinsicAdj hκ hg hκ_per hg_per hg_ne
    hW1 hW1_per hW2 hW2_per
  have heq : surfacePairInner g (intrinsicMobilityOp κ g W) W =
      surfacePairInner g (extrinsicToIntrinsicAdj κ g W) (extrinsicToIntrinsicAdj κ g W) :=
    surfacePairInner_extrinsicToIntrinsic_eq (hκ.of_le (by norm_num)) (hg.of_le (by norm_num))
      hg_per hg_ne hAW.1 hAW.2.1 hAW.2.2.1 hAW.2.2.2 (hW1.of_le (by norm_num)) hW1_per
      (hW2.of_le (by norm_num)) hW2_per
  refine ⟨heq, ?_⟩
  rw [heq, surfacePairInner_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
    mul_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (hg_pos s).le

/-- On `unitPerimeterCircle` with $W = (0, \sin(2\pi s))$, the $(2, 2)$ entry of
$\mathcal{M}\mathcal{M}^\dagger W$ at $s = 1/4$ is $8\pi^2 \ne 4\pi^2$ (`paperMobilityEntry22`). -/
theorem intrinsicMobilityOp_snd_ne_paperMobilityEntry22 :
    let κ := planarCurveCurv unitPerimeterCircle
    let g := planarCurveSpeed unitPerimeterCircle
    let W : PairFn := (fun _ ↦ 0, fun s ↦ Real.sin (2 * Real.pi * s))
    (intrinsicMobilityOp κ g W).2 (1 / 4) ≠ paperMobilityEntry22 κ g W.2 (1 / 4) := by
  intro κ g W
  have hκ : κ = fun _ ↦ 2 * Real.pi := funext planarCurveCurv_unitPerimeterCircle
  have hg : g = fun _ ↦ 1 := funext planarCurveSpeed_unitPerimeterCircle
  have hdf (u : ℝ) : HasDerivAt (fun x ↦ Real.sin (2 * Real.pi * x))
      (2 * Real.pi * Real.cos (2 * Real.pi * u)) u :=
    ((Real.hasDerivAt_sin _).comp u ((hasDerivAt_id' u).const_mul _)).congr_deriv (by ring)
  have hddf (u : ℝ) : HasDerivAt (deriv fun x ↦ Real.sin (2 * Real.pi * x))
      (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * u)) u := by
    rw [funext fun x ↦ (hdf x).deriv]
    exact (((Real.hasDerivAt_cos _).comp u
      ((hasDerivAt_id' u).const_mul _)).const_mul _).congr_deriv (by ring)
  have hlap : surfaceLaplacian (fun _ ↦ 1) (fun u ↦ Real.sin (2 * Real.pi * u)) (1 / 4) =
      -(4 * Real.pi ^ 2) := by
    simp only [surfaceLaplacian_def, surfaceGrad_real_apply,
      funext (surfaceGrad_real_apply (fun _ ↦ 1) _), div_one, (hddf (1 / 4)).deriv]
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hW2 : ContDiff ℝ 2 W.2 := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hM := (intrinsicMobilityOp_eq (κ := fun _ ↦ 2 * Real.pi) (g := fun _ ↦ 1) (W := W)
    contDiff_const contDiff_const (fun _ ↦ one_ne_zero) contDiff_const hW2 (1 / 4)).2
  rw [hκ, hg, hM, paperMobilityEntry22_def]
  simp only [W, surfaceHelmholtz_def, surfaceLaplacian_const, mul_zero, sub_zero, neg_zero,
    surfaceGrad_const, add_zero, one_pow, one_mul, hlap]
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  intro h; exact pow_ne_zero 2 Real.pi_pos.ne' (by linarith)

/-- Translational kernel of `firstOrderHessian` at a critical point ($\partial_\kappa \mathcal{E} =
0$). -/
theorem firstOrderHessian_surfaceGrad_eq_zero {f : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hf : ContDiff ℝ 3 (densityUncurry2 f)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hg_ne : ∀ s, g s ≠ 0) (hcrit : ∀ s, (firstOrderIntrinsicGrad f κ g).1 s = 0) :
    firstOrderHessian f κ g (surfaceGrad g κ, fun _ ↦ 0) = (fun _ ↦ 0, fun _ ↦ 0) := by
  let F := liftFirstOrderDensity f; let p := surfaceGrad g κ
  have hF : ContDiff ℝ 3 (densityUncurry3 F) := contDiff_liftFO hf
  have hp : ContDiff ℝ 2 p := contDiff_surfaceGrad_of hg (by norm_num) hg_ne hκ (by norm_num)
  have hX : ContDiff ℝ 2 (fun s ↦ ((0 : ℝ), p s, κ s)) :=
    contDiff_const.prodMk (hp.prodMk (hκ.of_le (by norm_num)))
  have hF₁ := contDiff_densityPartial (n := 2) hF (by norm_num) 1
  have hF₀ := contDiff_densityPartial (n := 2) hF (by norm_num) 0
  have hd_F₁ (s : ℝ) : surfaceGrad g (fun u ↦ densityPartial F 1 0 (p u) (κ u)) s =
      densityPartial₂ F 1 1 0 (p s) (κ s) * surfaceGrad g p s +
        densityPartial₂ F 1 0 0 (p s) (κ s) * p s := by
    have hd := hasDerivAt_comp3 (hF₁.differentiable (by norm_num))
      (hasDerivAt_const s (0 : ℝ)) (hp.differentiable (by norm_num) s).hasDerivAt
      (hκ.differentiable (by norm_num) s).hasDerivAt
    have hps : p s = deriv κ s / g s := surfaceGrad_real_apply g κ s
    rw [surfaceGrad_real_apply, hd.deriv, surfaceGrad_real_apply, hps]
    simp only [← densityPartial₂_def, mul_zero, zero_add]; field_simp [hg_ne s]
  have hd_F₀ (s : ℝ) : surfaceGrad g (fun u ↦ densityPartial F 0 0 (p u) (κ u)) s =
      densityPartial₂ F 1 0 0 (p s) (κ s) * surfaceGrad g p s +
        densityPartial₂ F 0 0 0 (p s) (κ s) * p s := by
    have hd := hasDerivAt_comp3 (hF₀.differentiable (by norm_num))
      (hasDerivAt_const s (0 : ℝ)) (hp.differentiable (by norm_num) s).hasDerivAt
      (hκ.differentiable (by norm_num) s).hasDerivAt
    have hps : p s = deriv κ s / g s := surfaceGrad_real_apply g κ s
    rw [surfaceGrad_real_apply, hd.deriv, surfaceGrad_real_apply, hps]
    simp only [← densityPartial₂_def, mul_zero, zero_add]
    rw [densityPartial₂_comm (hF.of_le (by norm_num)) 0 1]; field_simp [hg_ne s]
  have h1 (s : ℝ) : firstOrderLinKappa f κ g p s = 0 := by
    have h0 : surfaceGrad g (firstOrderIntrinsicGrad f κ g).1 s = 0 := by
      rw [funext hcrit, surfaceGrad_const]
    have hcd1 : ContDiff ℝ 1 (surfaceGrad g (fun u ↦ densityPartial F 1 0 (p u) (κ u))) :=
      contDiff_surfaceGrad_of hg (by norm_num) hg_ne (hF₁.comp hX) (by norm_num)
    have hcd0 : ContDiff ℝ 1 (fun u ↦ densityPartial F 0 0 (p u) (κ u)) :=
      (hF₀.comp hX).of_le (by norm_num)
    have hneg1 : DifferentiableAt ℝ
        (fun u ↦ -surfaceGrad g (fun x ↦ densityPartial F 1 0 (p x) (κ x)) u) s :=
      (hcd1.differentiable one_ne_zero s).neg
    have hstep : surfaceGrad g (firstOrderIntrinsicGrad f κ g).1 s =
        -surfaceGrad g (surfaceGrad g (fun u ↦ densityPartial F 1 0 (p u) (κ u))) s +
          surfaceGrad g (fun u ↦ densityPartial F 0 0 (p u) (κ u)) s := by
      rw [show (firstOrderIntrinsicGrad f κ g).1 = fun u ↦
          -surfaceGrad g (fun x ↦ densityPartial F 1 0 (p x) (κ x)) u +
            densityPartial F 0 0 (p u) (κ u) from rfl,
        surfaceGrad_add hneg1 (hcd0.differentiable one_ne_zero s) g, surfaceGrad_neg]
    have hcdA : ContDiff ℝ 1 (fun u ↦ densityPartial₂ F 1 1 0 (p u) (κ u) * surfaceGrad g p u) :=
      ((contDiff_densityPartial (n := 1) hF₁ (by norm_num) 1).comp (hX.of_le (by norm_num))).mul
        (contDiff_surfaceGrad_of hg (by norm_num) hg_ne hp (by norm_num))
    have hcdB : ContDiff ℝ 1 (fun u ↦ densityPartial₂ F 1 0 0 (p u) (κ u) * p u) :=
      ((contDiff_densityPartial (n := 1) hF₁ (by norm_num) 0).comp (hX.of_le (by norm_num))).mul
        (hp.of_le (by norm_num))
    rw [hstep, funext hd_F₁, surfaceGrad_add (hcdA.differentiable one_ne_zero s)
      (hcdB.differentiable one_ne_zero s) g, hd_F₀] at h0
    rw [firstOrderLinKappa_def]; dsimp only [F, p] at h0 ⊢; linarith
  have h2 (s : ℝ) : firstOrderLinMetric f κ g p s = 0 := by
    have hconst : ∀ u, g u * (firstOrderIntrinsicGrad f κ g).2 u =
        g 0 * (firstOrderIntrinsicGrad f κ g).2 0 := by
      rw [firstOrderIntrinsicGrad_eq_localIntrinsicGrad] at hcrit ⊢
      exact g_mul_partial_g_const_of_critical hF hκ hg hg_ne hcrit
    have h0 : surfaceGrad g (fun u ↦ g u * (firstOrderIntrinsicGrad f κ g).2 u) s = 0 := by
      rw [funext hconst, surfaceGrad_const]
    have hcancel : (fun u ↦ g u * (firstOrderIntrinsicGrad f κ g).2 u) =
        fun u ↦ -densityPartial F 1 0 (p u) (κ u) * p u + f (p u) (κ u) :=
      funext fun u ↦ by
        simp only [firstOrderIntrinsicGrad_snd_apply]; exact mul_div_cancel₀ _ (hg_ne u)
    have hd_f : surfaceGrad g (fun u ↦ f (p u) (κ u)) s =
        densityPartial F 1 0 (p s) (κ s) * surfaceGrad g p s +
          densityPartial F 0 0 (p s) (κ s) * p s := by
      have hd := hasDerivAt_comp3 (hF.differentiable (by norm_num))
        (hasDerivAt_const s (0 : ℝ)) (hp.differentiable (by norm_num) s).hasDerivAt
        (hκ.differentiable (by norm_num) s).hasDerivAt
      have hps : p s = deriv κ s / g s := surfaceGrad_real_apply g κ s
      rw [surfaceGrad_real_apply, hd.deriv, surfaceGrad_real_apply, hps]
      simp only [mul_zero, zero_add]; field_simp [hg_ne s]
    have hcd1 : ContDiff ℝ 1 (fun u ↦ densityPartial F 1 0 (p u) (κ u)) :=
      (hF₁.comp hX).of_le (by norm_num)
    have hcdf : ContDiff ℝ 1 (fun u ↦ f (p u) (κ u)) :=
      ((hF.of_le (by norm_num)).comp hX).of_le (by norm_num)
    have hneg1 : DifferentiableAt ℝ (fun u ↦ -densityPartial F 1 0 (p u) (κ u)) s :=
      (hcd1.differentiable one_ne_zero s).neg
    have hprod : DifferentiableAt ℝ (fun u ↦ -densityPartial F 1 0 (p u) (κ u) * p u) s :=
      hneg1.mul (hp.differentiable (by norm_num) s)
    rw [hcancel, surfaceGrad_add hprod (hcdf.differentiable one_ne_zero s) g,
      surfaceGrad_mul hneg1 (hp.differentiable (by norm_num) s) g,
      surfaceGrad_neg, hd_F₁, hd_f] at h0
    rw [firstOrderLinMetric_def]; dsimp only [F, p] at h0 ⊢; linarith
  ext s
  · rw [firstOrderHessian_fst_apply]; simp [p, firstOrderLinMetricAdj_def, h1 s]
  · rw [firstOrderHessian_snd_apply]; simp [p, h2 s]

/-- Translational kernel of the equilibrium linearized flow `firstOrderLinearizedFlow`. -/
theorem firstOrderLinearizedFlow_surfaceGrad_eq_zero {f : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hf : ContDiff ℝ 3 (densityUncurry2 f)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hg_ne : ∀ s, g s ≠ 0) (hcrit : ∀ s, (firstOrderIntrinsicGrad f κ g).1 s = 0) :
    firstOrderLinearizedFlow f κ g (surfaceGrad g κ, fun _ ↦ 0) = (fun _ ↦ 0, fun _ ↦ 0) := by
  have hH := firstOrderHessian_surfaceGrad_eq_zero hf hκ hg hg_ne hcrit
  have hAdj0 : extrinsicToIntrinsicAdj κ g (fun _ ↦ 0, fun _ ↦ 0) = (fun _ ↦ 0, fun _ ↦ 0) := by
    ext s <;> simp [surfaceHelmholtz_def]
  ext s
  · rw [firstOrderLinearizedFlow_fst_apply, hH]
    simp [intrinsicMobilityOp_def, hAdj0, surfaceHelmholtz_def]
  · rw [firstOrderLinearizedFlow_snd_apply, hH]
    simp [intrinsicMobilityOp_def, hAdj0]

end Papers.arxiv_2501_15342
