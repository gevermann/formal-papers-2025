module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın, Nursemin Çavdar,
   Mahmut Ergüt, "Constant curvature curves in dual affine and dual Lorentz-Minkowski planes",
   arXiv:2512.01593, https://arxiv.org/abs/2512.01593. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.EquiaffineFrenet
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2512_01593.DualAffineCurves

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Real Blaschke Conic Normal Forms and Third-Order Constant-Coefficient ODEs

Real equiaffine conic normal forms, non-sufficiency of dual non-degeneracy for equiaffine
arc-length reparametrization, and constant-coefficient third-order ODE characterizations used
in the classification of constant-curvature curves in the dual affine plane $\mathbb{D}^2$.

## Main declarations

* `parabolaModel`, `ellipseModel`, `hyperbolaModel`, `parabolaModel_quad`, `ellipseModel_quad`,
  `hyperbolaModel_quad`: real Blaschke conic normal forms and their quadratic equations.
* `exists_equiaffineMap_parabolaModel_iff`, `exists_equiaffineMap_ellipseModel_iff`,
  `exists_equiaffineMap_hyperbolaModel_iff`: real equiaffine classification of constant-curvature
  curves bridged from `Affine.isEquiaffineArcLengthOn_and_curvature_eq_{zero,sq,neg_sq}_iff`.
* `remark_eqarc_nondegenerate_not_sufficient`: explicit smooth non-degenerate dual curve
  admitting no equiaffine arc-length reparametrization.
* `ode_third_deriv_eq_const_iff`, `ode_third_deriv_add_four_mul_iff`,
  `ode_third_deriv_sub_four_mul_iff`: third-order constant-coefficient ODE characterizations on
  nonempty open convex intervals.

## Source correspondence

* `dualcurves.tex`: Section 2 (real conic normal forms
  $y = \frac{1}{2} x^2$ and $r_\alpha x^2 + r_\alpha^2 y^2 = 1$) and Section 3 (remark after
  Proposition `\label{eqarc}` and ODE integration supporting `\label{eqcurva0}` and
  `\label{eqcurva01}`).

## Formalization Notes

None in this module; see `Papers/arxiv_2512_01593/DualAffineConstantCurvature.lean` and
`README.md#formalization-notes`.
-/

public section

open Set DualNumber TrivSqZeroExt
open scoped Matrix Topology

namespace Papers.arxiv_2512_01593

/-! ### 1. Calculus and Linear-Algebra Helpers -/

section Helpers

/-- Derivatives of functions agreeing on an open set `I` agree on `I`. -/
theorem eqOn_open_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → E} (h : Set.EqOn f g I) :
    Set.EqOn (deriv f) (deriv g) I :=
  fun _ hs ↦ (Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hs, h⟩).deriv_eq

/-- Coordinatewise derivative of a 2-vector function `u ↦ ![f u, g u]`. -/
theorem deriv_fin2 {f g f' g' : ℝ → ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hg : ∀ u, HasDerivAt g (g' u) u) :
    deriv (fun u ↦ ![f u, g u]) = fun u ↦ ![f' u, g' u] :=
  funext fun u ↦ (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hf u; exact hg u]).deriv

/-- Smoothness of a 2-vector function `u ↦ ![f u, g u]` from coordinate smoothness. -/
theorem contDiff_fin2 {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun u ↦ ![f u, g u]) :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact hf; exact hg]

/-- Standard basis expansion in `Fin 2 → ℝ`. -/
theorem fin2_eq_basis_comb (v : Fin 2 → ℝ) :
    v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • ![0, 1] := by
  ext i; fin_cases i <;> simp

/-- Action of an affine equivalence on `Fin 2 → ℝ` in standard basis coordinates. -/
theorem affineEquiv_apply_eq_comb (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ) :
    T v = T 0 + v 0 • T.linear ![1, 0] + v 1 • T.linear ![0, 1] := by
  have h0 : T v = T 0 + T.linear v := by
    simpa only [vadd_eq_add, add_zero, add_comm] using T.map_vadd (0 : Fin 2 → ℝ) v
  rw [h0]
  conv_lhs => rw [fin2_eq_basis_comb v]
  rw [map_add, map_smul, map_smul, add_assoc]

/-- An equiaffine map preserves the determinant of the standard basis. -/
theorem det2_affineEquiv_basis {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hT : IsEquiaffineMap T) :
    det2 (T.linear ![1, 0]) (T.linear ![0, 1]) = 1 := by
  have h := det2_linearMap_comp (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ![1, 0] ![0, 1]
  rw [(isEquiaffineMap_iff T).mp hT, one_mul] at h
  simpa [det2_apply] using h

/-- Regularity is preserved by `dualEquiaffineOfReal T`. -/
theorem contDiffAt_dualEquiaffineOfReal {n : WithTop ℕ∞}
    (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ n γ s) :
    ContDiffAt ℝ n (fun u ↦ dualEquiaffineOfReal T (γ u)) s := by
  rw [contDiffAt_dualVec_iff] at hγ ⊢
  have h1 : dualVecReal ∘ (fun u ↦ dualEquiaffineOfReal T (γ u)) =
      fun u ↦ T.linear.toContinuousLinearMap ((dualVecReal ∘ γ) u) + T 0 := by
    funext u
    have hmap := T.map_vadd (0 : Fin 2 → ℝ) ((dualVecReal ∘ γ) u)
    simpa [dualVecReal_dualEquiaffineOfReal] using hmap
  have h2 : dualVecDual ∘ (fun u ↦ dualEquiaffineOfReal T (γ u)) =
      fun u ↦ T.linear.toContinuousLinearMap ((dualVecDual ∘ γ) u) := rfl
  exact ⟨h1 ▸ (T.linear.toContinuousLinearMap.contDiff.contDiffAt.comp s hγ.1).add contDiffAt_const,
    h2 ▸ T.linear.toContinuousLinearMap.contDiff.contDiffAt.comp s hγ.2⟩

/-- Congruence of `IsDualEquiaffineArcLengthOn` for curves agreeing on an open set `I`. -/
theorem isDualEquiaffineArcLengthOn_congr_of_eqOn {I : Set ℝ} (hI_open : IsOpen I)
    {γ₁ γ₂ : ℝ → Fin 2 → DualNumber ℝ} (hEq : Set.EqOn γ₁ γ₂ I) :
    IsDualEquiaffineArcLengthOn γ₁ I ↔ IsDualEquiaffineArcLengthOn γ₂ I := by
  have h1 := eqOn_open_deriv hI_open hEq
  have h2 := eqOn_open_deriv hI_open h1
  constructor <;> intro h s hs
  · have hev : γ₂ =ᶠ[𝓝 s] γ₁ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds hs, hEq.symm⟩
    exact ⟨(h s hs).1.congr_of_eventuallyEq hev, by rw [← h1 hs, ← h2 hs]; exact (h s hs).2⟩
  · have hev : γ₁ =ᶠ[𝓝 s] γ₂ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds hs, hEq⟩
    exact ⟨(h s hs).1.congr_of_eventuallyEq hev, by rw [h1 hs, h2 hs]; exact (h s hs).2⟩

/-- Congruence of `dualEquiaffineCurvature` for curves agreeing on an open set `I`. -/
theorem dualEquiaffineCurvature_congr_of_eqOn {I : Set ℝ} (hI_open : IsOpen I)
    {γ₁ γ₂ : ℝ → Fin 2 → DualNumber ℝ} (hEq : Set.EqOn γ₁ γ₂ I) {s : ℝ} (hs : s ∈ I) :
    dualEquiaffineCurvature γ₁ s = dualEquiaffineCurvature γ₂ s := by
  have h1 := eqOn_open_deriv hI_open hEq
  have h2 := eqOn_open_deriv hI_open h1
  have h3 := eqOn_open_deriv hI_open h2
  rw [dualEquiaffineCurvature_apply, dualEquiaffineCurvature_apply, h2 hs, h3 hs]

/-- Pullback of `det2` under a `2 × 2` matrix scales by `A.det`. -/
theorem det2_matrix_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    det2 (A *ᵥ u) (A *ᵥ v) = A.det * det2 u v := by
  simp only [det2_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private lemma hasDerivAt_linearMap_comp_fin2 (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    {f : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {s : ℝ} (hf : HasDerivAt f v s) :
    HasDerivAt (fun u ↦ L (f u)) (L v) s :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf

/-- First and second derivatives of `u ↦ A *ᵥ α u + b`. -/
theorem deriv2_matrix_mulVec_add (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    {α : ℝ → Fin 2 → ℝ} {s : ℝ} (hα : ContDiffAt ℝ 2 α s) :
    deriv (fun u ↦ A *ᵥ α u + b) s = A *ᵥ deriv α s ∧
    deriv (deriv (fun u ↦ A *ᵥ α u + b)) s = A *ᵥ deriv (deriv α) s := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' A
  have hd1 : ∀ {u}, ContDiffAt ℝ 1 α u → deriv (fun t ↦ A *ᵥ α t + b) u = A *ᵥ deriv α u :=
    fun hu ↦ by
      have h := (hasDerivAt_linearMap_comp_fin2 L
        (hu.differentiableAt one_ne_zero).hasDerivAt).add_const b
      simpa [L] using h.deriv
  have hev : deriv (fun t ↦ A *ᵥ α t + b) =ᶠ[𝓝 s] fun t ↦ A *ᵥ deriv α t := by
    filter_upwards [hα.eventually (by simp)] with u hu
    exact hd1 (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  refine ⟨hd1 (hα.of_le (by norm_num)), hev.deriv_eq.trans ?_⟩
  have h2 := hasDerivAt_linearMap_comp_fin2 L
    ((hα.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  simpa [L] using h2.deriv

/-- First and second derivatives of `u ↦ L (β u)` for a linear map `L`. -/
theorem deriv2_linear_comp_fin2 (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    {β : ℝ → Fin 2 → ℝ} {s : ℝ} (hβ : ContDiffAt ℝ 2 β s) :
    deriv (fun u ↦ L (β u)) s = L (deriv β s) ∧
    deriv (deriv (fun u ↦ L (β u))) s = L (deriv (deriv β) s) := by
  have h1 : ∀ {u}, ContDiffAt ℝ 1 β u → deriv (fun t ↦ L (β t)) u = L (deriv β u) := fun hu ↦
    (hasDerivAt_linearMap_comp_fin2 L (hu.differentiableAt one_ne_zero).hasDerivAt).deriv
  have hev : deriv (fun t ↦ L (β t)) =ᶠ[𝓝 s] fun t ↦ L (deriv β t) := by
    filter_upwards [hβ.eventually (by simp)] with u hu
    exact h1 (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  exact ⟨h1 (hβ.of_le (by norm_num)), hev.deriv_eq.trans
    (hasDerivAt_linearMap_comp_fin2 L
      ((hβ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv⟩

/-- Derivative of `u ↦ Real.cos (ω * u)`. -/
theorem hasDerivAt_cos_mul (ω s : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (ω * u)) (-ω * Real.sin (ω * s)) s :=
  ((Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).congr_deriv (by ring)

/-- Derivative of `u ↦ Real.sin (ω * u)`. -/
theorem hasDerivAt_sin_mul (ω s : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (ω * u)) (ω * Real.cos (ω * s)) s :=
  ((Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).congr_deriv (by ring)

/-- Derivative of `u ↦ Real.cosh (ω * u)`. -/
theorem hasDerivAt_cosh_mul (ω s : ℝ) :
    HasDerivAt (fun u ↦ Real.cosh (ω * u)) (ω * Real.sinh (ω * s)) s :=
  ((Real.hasDerivAt_cosh (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).congr_deriv (by ring)

/-- Derivative of `u ↦ Real.sinh (ω * u)`. -/
theorem hasDerivAt_sinh_mul (ω s : ℝ) :
    HasDerivAt (fun u ↦ Real.sinh (ω * u)) (ω * Real.cosh (ω * s)) s :=
  ((Real.hasDerivAt_sinh (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).congr_deriv (by ring)

end Helpers

/-! ### 2. Real Blaschke Conic Normal Forms -/

section RealBlaschkeConics

/-- Standard equiaffine parabola normal form $\alpha(s) = (s, s^2 / 2)$ with $\kappa_\alpha = 0$.
-/
noncomputable def parabolaModel (s : ℝ) : Fin 2 → ℝ := ![s, s ^ 2 / 2]

/-- Definitional formula for `parabolaModel`. -/
theorem parabolaModel_def (s : ℝ) : parabolaModel s = ![s, s ^ 2 / 2] := by rfl

/-- First coordinate of `parabolaModel`. -/
@[simp] theorem parabolaModel_apply_zero (s : ℝ) : parabolaModel s 0 = s := by rfl

/-- Second coordinate of `parabolaModel`. -/
@[simp] theorem parabolaModel_apply_one (s : ℝ) : parabolaModel s 1 = s ^ 2 / 2 := by rfl

/-- Quadratic curve equation $y = \frac{1}{2} x^2$ for `parabolaModel`. -/
theorem parabolaModel_quad (s : ℝ) :
    parabolaModel s 1 = (1 / 2 : ℝ) * (parabolaModel s 0) ^ 2 := by
  simp; ring

/-- Standard equiaffine ellipse normal form
$\alpha(s) = (\sin(\sqrt{r} s) / \sqrt{r}, -\cos(\sqrt{r} s) / r)$ for $r > 0$. -/
noncomputable def ellipseModel (r : ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (Real.sqrt r * s) / Real.sqrt r, -Real.cos (Real.sqrt r * s) / r]

/-- Definitional formula for `ellipseModel`. -/
theorem ellipseModel_def (r s : ℝ) :
    ellipseModel r s =
      ![Real.sin (Real.sqrt r * s) / Real.sqrt r, -Real.cos (Real.sqrt r * s) / r] := by rfl

/-- First coordinate of `ellipseModel`. -/
@[simp] theorem ellipseModel_apply_zero (r s : ℝ) :
    ellipseModel r s 0 = Real.sin (Real.sqrt r * s) / Real.sqrt r := by rfl

/-- Second coordinate of `ellipseModel`. -/
@[simp] theorem ellipseModel_apply_one (r s : ℝ) :
    ellipseModel r s 1 = -Real.cos (Real.sqrt r * s) / r := by rfl

/-- Quadratic curve equation $r x^2 + r^2 y^2 = 1$ for `ellipseModel` with $r > 0$. -/
theorem ellipseModel_quad {r : ℝ} (hr : 0 < r) (s : ℝ) :
    r * (ellipseModel r s 0) ^ 2 + r ^ 2 * (ellipseModel r s 1) ^ 2 = 1 := by
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hr0 : r ≠ 0 := hr.ne'
  simp only [ellipseModel_apply_zero, ellipseModel_apply_one, div_pow, hsq, neg_sq]
  field_simp
  linear_combination Real.sin_sq_add_cos_sq (Real.sqrt r * s)

/-- Standard equiaffine hyperbola normal form
$\alpha(s) = (\sinh(\sqrt{-r} s) / \sqrt{-r}, -\cosh(\sqrt{-r} s) / r)$ for $r < 0$. -/
noncomputable def hyperbolaModel (r : ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![Real.sinh (Real.sqrt (-r) * s) / Real.sqrt (-r), -Real.cosh (Real.sqrt (-r) * s) / r]

/-- Definitional formula for `hyperbolaModel`. -/
theorem hyperbolaModel_def (r s : ℝ) :
    hyperbolaModel r s =
      ![Real.sinh (Real.sqrt (-r) * s) / Real.sqrt (-r), -Real.cosh (Real.sqrt (-r) * s) / r] := by
  rfl

/-- First coordinate of `hyperbolaModel`. -/
@[simp] theorem hyperbolaModel_apply_zero (r s : ℝ) :
    hyperbolaModel r s 0 = Real.sinh (Real.sqrt (-r) * s) / Real.sqrt (-r) := by rfl

/-- Second coordinate of `hyperbolaModel`. -/
@[simp] theorem hyperbolaModel_apply_one (r s : ℝ) :
    hyperbolaModel r s 1 = -Real.cosh (Real.sqrt (-r) * s) / r := by rfl

/-- Quadratic curve equation $r x^2 + r^2 y^2 = 1$ for `hyperbolaModel` with $r < 0$. -/
theorem hyperbolaModel_quad {r : ℝ} (hr : r < 0) (s : ℝ) :
    r * (hyperbolaModel r s 0) ^ 2 + r ^ 2 * (hyperbolaModel r s 1) ^ 2 = 1 := by
  have hsq : Real.sqrt (-r) ^ 2 = -r := Real.sq_sqrt (neg_nonneg.mpr hr.le)
  have hr0 : r ≠ 0 := hr.ne
  simp only [hyperbolaModel_apply_zero, hyperbolaModel_apply_one, div_pow, hsq, neg_sq]
  field_simp
  linear_combination Real.cosh_sq_sub_sinh_sq (Real.sqrt (-r) * s)

/-- Smoothness of `parabolaModel`. -/
theorem contDiff_parabolaModel : ContDiff ℝ ⊤ parabolaModel :=
  contDiff_fin2 contDiff_id ((contDiff_id.pow 2).div_const 2)

/-- First derivative of `parabolaModel`. -/
theorem deriv_parabolaModel : deriv parabolaModel = fun s ↦ ![1, s] :=
  deriv_fin2 (fun u ↦ hasDerivAt_id' u)
    (fun u ↦ ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring))

/-- Second derivative of `parabolaModel`. -/
theorem deriv2_parabolaModel : deriv (deriv parabolaModel) = fun _ ↦ ![0, 1] := by
  rw [deriv_parabolaModel]
  exact deriv_fin2 (fun u ↦ hasDerivAt_const u (1 : ℝ)) (fun u ↦ hasDerivAt_id' u)

/-- Smoothness of `ellipseModel r`. -/
theorem contDiff_ellipseModel (r : ℝ) : ContDiff ℝ ⊤ (ellipseModel r) :=
  contDiff_fin2
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const (Real.sqrt r))
    (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg).div_const r)

/-- First derivative of `ellipseModel r` for `0 < r`. -/
theorem deriv_ellipseModel {r : ℝ} (hr : 0 < r) :
    deriv (ellipseModel r) = fun s ↦
      ![Real.cos (Real.sqrt r * s), Real.sin (Real.sqrt r * s) / Real.sqrt r] := by
  have hω : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hr0 : r ≠ 0 := hr.ne'
  refine deriv_fin2
    (fun u ↦ ((hasDerivAt_sin_mul (Real.sqrt r) u).div_const (Real.sqrt r)).congr_deriv
      (by rw [mul_div_cancel_left₀ _ hω]))
    (fun u ↦ (((hasDerivAt_cos_mul (Real.sqrt r) u).neg).div_const r).congr_deriv ?_)
  have h : -(-Real.sqrt r * Real.sin (Real.sqrt r * u)) / r =
      Real.sin (Real.sqrt r * u) / Real.sqrt r := by
    rw [div_eq_div_iff hr0 hω]
    linear_combination Real.sin (Real.sqrt r * u) * hsq
  exact h

/-- Second derivative of `ellipseModel r` for `0 < r`. -/
theorem deriv2_ellipseModel {r : ℝ} (hr : 0 < r) :
    deriv (deriv (ellipseModel r)) = fun s ↦
      ![-Real.sqrt r * Real.sin (Real.sqrt r * s), Real.cos (Real.sqrt r * s)] := by
  have hω : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  rw [deriv_ellipseModel hr]
  exact deriv_fin2 (fun u ↦ hasDerivAt_cos_mul (Real.sqrt r) u)
    (fun u ↦ ((hasDerivAt_sin_mul (Real.sqrt r) u).div_const (Real.sqrt r)).congr_deriv
      (by rw [mul_div_cancel_left₀ _ hω]))

/-- Smoothness of `hyperbolaModel r`. -/
theorem contDiff_hyperbolaModel (r : ℝ) : ContDiff ℝ ⊤ (hyperbolaModel r) :=
  contDiff_fin2
    ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const (Real.sqrt (-r)))
    (((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).neg).div_const r)

/-- First derivative of `hyperbolaModel r` for `r < 0`. -/
theorem deriv_hyperbolaModel {r : ℝ} (hr : r < 0) :
    deriv (hyperbolaModel r) = fun s ↦
      ![Real.cosh (Real.sqrt (-r) * s), Real.sinh (Real.sqrt (-r) * s) / Real.sqrt (-r)] := by
  have hω : Real.sqrt (-r) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne'
  have hsq : Real.sqrt (-r) ^ 2 = -r := Real.sq_sqrt (neg_nonneg.mpr hr.le)
  have hr0 : r ≠ 0 := hr.ne
  refine deriv_fin2
    (fun u ↦ ((hasDerivAt_sinh_mul (Real.sqrt (-r)) u).div_const (Real.sqrt (-r))).congr_deriv
      (by rw [mul_div_cancel_left₀ _ hω]))
    (fun u ↦ (((hasDerivAt_cosh_mul (Real.sqrt (-r)) u).neg).div_const r).congr_deriv ?_)
  have h : -(Real.sqrt (-r) * Real.sinh (Real.sqrt (-r) * u)) / r =
      Real.sinh (Real.sqrt (-r) * u) / Real.sqrt (-r) := by
    rw [div_eq_div_iff hr0 hω]
    linear_combination -Real.sinh (Real.sqrt (-r) * u) * hsq
  exact h

/-- Second derivative of `hyperbolaModel r` for `r < 0`. -/
theorem deriv2_hyperbolaModel {r : ℝ} (hr : r < 0) :
    deriv (deriv (hyperbolaModel r)) = fun s ↦
      ![Real.sqrt (-r) * Real.sinh (Real.sqrt (-r) * s), Real.cosh (Real.sqrt (-r) * s)] := by
  have hω : Real.sqrt (-r) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne'
  rw [deriv_hyperbolaModel hr]
  exact deriv_fin2 (fun u ↦ hasDerivAt_cosh_mul (Real.sqrt (-r)) u)
    (fun u ↦ ((hasDerivAt_sinh_mul (Real.sqrt (-r)) u).div_const (Real.sqrt (-r))).congr_deriv
      (by rw [mul_div_cancel_left₀ _ hω]))

/-- Equiaffine characterization of `parabolaModel`: a `C^3` planar curve on a nonempty open convex
interval has equiaffine arc-length and vanishing curvature if and only if it maps to
`parabolaModel` under a real equiaffine transformation. -/
theorem exists_equiaffineMap_parabolaModel_iff {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {α : ℝ → Fin 2 → ℝ} (hα : ∀ s ∈ I, ContDiffAt ℝ 3 α s) :
    (Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ α) I ∧
      ∀ s ∈ I, Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α) s = 0) ↔
      ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∀ s ∈ I, T (α s) = parabolaModel s := by
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hcd : ∀ s ∈ I, ContDiffAt ℝ 3 (finTwoToEuclid ∘ α) s := fun s hs ↦
    finTwoToEuclid.contDiff.contDiffAt.comp s (hα s hs)
  rw [Affine.isEquiaffineArcLengthOn_and_curvature_eq_zero_iff hV Affine.planarDetForm hI_ne
    hI_open hI_conv hcd]
  constructor
  · rintro ⟨p₀, v₁, v₂, hdet, hEq⟩
    let q₀ := finTwoToEuclid.symm p₀
    let w₁ := finTwoToEuclid.symm v₁
    let w₂ := finTwoToEuclid.symm v₂
    have hdet' : det2 w₁ w₂ = 1 := by
      rw [det2_eq_planarDetForm]; simpa [w₁, w₂] using hdet
    let S := affineEquivOfVectors w₁ w₂ hdet' q₀
    refine ⟨S.symm, isEquiaffineMap_symm (isEquiaffineMap_affineEquivOfVectors w₁ w₂ hdet' q₀),
      fun s hs ↦ ?_⟩
    apply S.injective
    rw [S.apply_symm_apply, affineEquivOfVectors_apply]
    have hpull := congrArg finTwoToEuclid.symm (hEq s hs)
    simpa [q₀, w₁, w₂, parabolaModel_def] using hpull
  · rintro ⟨T, hT, hEq⟩
    have hTsym : IsEquiaffineMap T.symm := isEquiaffineMap_symm hT
    let q₀ := T.symm 0
    let w₁ := T.symm.linear ![1, 0]
    let w₂ := T.symm.linear ![0, 1]
    refine ⟨finTwoToEuclid q₀, finTwoToEuclid w₁, finTwoToEuclid w₂, ?_, fun s hs ↦ ?_⟩
    · rw [← det2_eq_planarDetForm]; exact det2_affineEquiv_basis hTsym
    · have hαs : α s = T.symm (parabolaModel s) := by rw [← hEq s hs, T.symm_apply_apply]
      have hcomb := affineEquiv_apply_eq_comb T.symm (parabolaModel s)
      rw [← hαs] at hcomb
      simpa [q₀, w₁, w₂, parabolaModel_apply_zero, parabolaModel_apply_one] using
        congrArg finTwoToEuclid hcomb

/-- Equiaffine characterization of `ellipseModel` for positive constant curvature $r > 0$. -/
theorem exists_equiaffineMap_ellipseModel_iff {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {α : ℝ → Fin 2 → ℝ} (hα : ∀ s ∈ I, ContDiffAt ℝ 3 α s) {r : ℝ} (hr : 0 < r) :
    (Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ α) I ∧
      ∀ s ∈ I, Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α) s = r) ↔
      ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∀ s ∈ I, T (α s) = ellipseModel r s := by
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hωpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hωne : Real.sqrt r ≠ 0 := hωpos.ne'
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hr0 : r ≠ 0 := hr.ne'
  have hcd : ∀ s ∈ I, ContDiffAt ℝ 3 (finTwoToEuclid ∘ α) s := fun s hs ↦
    finTwoToEuclid.contDiff.contDiffAt.comp s (hα s hs)
  have hiff := Affine.isEquiaffineArcLengthOn_and_curvature_eq_sq_iff hV Affine.planarDetForm
    hI_ne hI_open hI_conv hcd hωpos
  rw [hsq] at hiff
  rw [hiff]
  constructor
  · rintro ⟨c₀, u₁, u₂, hdet, hEq⟩
    let q₀ := finTwoToEuclid.symm c₀
    let v₁ := finTwoToEuclid.symm u₁
    let v₂ := finTwoToEuclid.symm u₂
    have hdetv : Real.sqrt r ^ 3 * det2 v₁ v₂ = 1 := by
      rw [det2_eq_planarDetForm]; simpa [v₁, v₂] using hdet
    let w₁ := Real.sqrt r • v₂
    let w₂ := (-r) • v₁
    have hdetw : det2 w₁ w₂ = 1 := by
      rw [det2_smul_left, det2_smul_right, det2_swap]
      have : Real.sqrt r * (-r * -det2 v₁ v₂) = Real.sqrt r ^ 3 * det2 v₁ v₂ := by
        linear_combination Real.sqrt r * det2 v₁ v₂ * hsq.symm
      rw [this, hdetv]
    let S := affineEquivOfVectors w₁ w₂ hdetw q₀
    refine ⟨S.symm, isEquiaffineMap_symm (isEquiaffineMap_affineEquivOfVectors w₁ w₂ hdetw q₀),
      fun s hs ↦ ?_⟩
    apply S.injective
    rw [S.apply_symm_apply, affineEquivOfVectors_apply]
    have hpull := congrArg finTwoToEuclid.symm (hEq s hs)
    simp only [Function.comp_apply, map_add, map_smul,
      ContinuousLinearEquiv.symm_apply_apply] at hpull
    rw [hpull]
    have h1 : Real.sin (Real.sqrt r * s) / Real.sqrt r * Real.sqrt r =
        Real.sin (Real.sqrt r * s) := div_mul_cancel₀ _ hωne
    have h2 : -Real.cos (Real.sqrt r * s) / r * -r = Real.cos (Real.sqrt r * s) := by
      field_simp [hr0]
    simp only [ellipseModel_apply_zero, ellipseModel_apply_one, w₁, w₂, smul_smul, h1, h2]
    dsimp only [q₀, v₁, v₂]
    abel
  · rintro ⟨T, hT, hEq⟩
    have hTsym : IsEquiaffineMap T.symm := isEquiaffineMap_symm hT
    let q₀ := T.symm 0
    let w₁ := T.symm.linear ![1, 0]
    let w₂ := T.symm.linear ![0, 1]
    have hdetw : det2 w₁ w₂ = 1 := det2_affineEquiv_basis hTsym
    let v₁ := (-1 / r) • w₂
    let v₂ := (1 / Real.sqrt r) • w₁
    refine ⟨finTwoToEuclid q₀, finTwoToEuclid v₁, finTwoToEuclid v₂, ?_, fun s hs ↦ ?_⟩
    · rw [← det2_eq_planarDetForm, det2_smul_left, det2_smul_right, det2_swap, hdetw]
      have : Real.sqrt r ^ 3 * (-1 / r * (1 / Real.sqrt r * -1)) =
          Real.sqrt r ^ 2 / r := by field_simp [hr0, hωne]
      rw [this, hsq, div_self hr0]
    · have hαs : α s = T.symm (ellipseModel r s) := by rw [← hEq s hs, T.symm_apply_apply]
      have hcomb := affineEquiv_apply_eq_comb T.symm (ellipseModel r s)
      rw [← hαs] at hcomb
      have hre : α s = q₀ + Real.cos (Real.sqrt r * s) • v₁ +
          Real.sin (Real.sqrt r * s) • v₂ := by
        rw [hcomb]
        simp only [ellipseModel_apply_zero, ellipseModel_apply_one, v₁, v₂, smul_smul,
          show Real.cos (Real.sqrt r * s) * (-1 / r) = -Real.cos (Real.sqrt r * s) / r by ring,
          show Real.sin (Real.sqrt r * s) * (1 / Real.sqrt r) =
            Real.sin (Real.sqrt r * s) / Real.sqrt r by ring]
        abel
      simpa [Function.comp_apply, map_add, map_smul] using congrArg finTwoToEuclid hre

/-- Equiaffine characterization of `hyperbolaModel` for negative constant curvature $r < 0$. -/
theorem exists_equiaffineMap_hyperbolaModel_iff {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {α : ℝ → Fin 2 → ℝ} (hα : ∀ s ∈ I, ContDiffAt ℝ 3 α s) {r : ℝ} (hr : r < 0) :
    (Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ α) I ∧
      ∀ s ∈ I, Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α) s = r) ↔
      ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∀ s ∈ I, T (α s) = hyperbolaModel r s := by
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hωpos : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr (neg_pos.mpr hr)
  have hωne : Real.sqrt (-r) ≠ 0 := hωpos.ne'
  have hsq : Real.sqrt (-r) ^ 2 = -r := Real.sq_sqrt (neg_nonneg.mpr hr.le)
  have hr0 : r ≠ 0 := hr.ne
  have hcd : ∀ s ∈ I, ContDiffAt ℝ 3 (finTwoToEuclid ∘ α) s := fun s hs ↦
    finTwoToEuclid.contDiff.contDiffAt.comp s (hα s hs)
  have hiff := Affine.isEquiaffineArcLengthOn_and_curvature_eq_neg_sq_iff hV Affine.planarDetForm
    hI_ne hI_open hI_conv hcd hωpos
  rw [hsq, neg_neg] at hiff
  rw [hiff]
  constructor
  · rintro ⟨c₀, u₁, u₂, hdet, hEq⟩
    let q₀ := finTwoToEuclid.symm c₀
    let v₁ := finTwoToEuclid.symm u₁
    let v₂ := finTwoToEuclid.symm u₂
    have hdetv : Real.sqrt (-r) ^ 3 * det2 v₁ v₂ = 1 := by
      rw [det2_eq_planarDetForm]; simpa [v₁, v₂] using hdet
    let w₁ := Real.sqrt (-r) • v₁
    let w₂ := (-r) • v₂
    have hdetw : det2 w₁ w₂ = 1 := by
      rw [det2_smul_left, det2_smul_right]
      have : Real.sqrt (-r) * (-r * det2 v₁ v₂) = Real.sqrt (-r) ^ 3 * det2 v₁ v₂ := by
        linear_combination Real.sqrt (-r) * det2 v₁ v₂ * hsq.symm
      rw [this, hdetv]
    let S := affineEquivOfVectors w₁ w₂ hdetw q₀
    refine ⟨S.symm, isEquiaffineMap_symm (isEquiaffineMap_affineEquivOfVectors w₁ w₂ hdetw q₀),
      fun s hs ↦ ?_⟩
    apply S.injective
    rw [S.apply_symm_apply, affineEquivOfVectors_apply]
    have hpull := congrArg finTwoToEuclid.symm (hEq s hs)
    simp only [Function.comp_apply, map_add, map_smul,
      ContinuousLinearEquiv.symm_apply_apply] at hpull
    rw [hpull]
    have h1 : Real.sinh (Real.sqrt (-r) * s) / Real.sqrt (-r) * Real.sqrt (-r) =
        Real.sinh (Real.sqrt (-r) * s) := div_mul_cancel₀ _ hωne
    have h2 : -Real.cosh (Real.sqrt (-r) * s) / r * -r = Real.cosh (Real.sqrt (-r) * s) := by
      field_simp [hr0]
    simp only [hyperbolaModel_apply_zero, hyperbolaModel_apply_one, w₁, w₂, smul_smul, h1, h2]
    rfl
  · rintro ⟨T, hT, hEq⟩
    have hTsym : IsEquiaffineMap T.symm := isEquiaffineMap_symm hT
    let q₀ := T.symm 0
    let w₁ := T.symm.linear ![1, 0]
    let w₂ := T.symm.linear ![0, 1]
    have hdetw : det2 w₁ w₂ = 1 := det2_affineEquiv_basis hTsym
    let v₁ := (1 / Real.sqrt (-r)) • w₁
    let v₂ := (-1 / r) • w₂
    refine ⟨finTwoToEuclid q₀, finTwoToEuclid v₁, finTwoToEuclid v₂, ?_, fun s hs ↦ ?_⟩
    · rw [← det2_eq_planarDetForm, det2_smul_left, det2_smul_right, hdetw]
      have : Real.sqrt (-r) ^ 3 * (1 / Real.sqrt (-r) * (-1 / r * 1)) =
          Real.sqrt (-r) ^ 2 / (-r) := by field_simp [hr0, hωne]
      rw [this, hsq, div_self (neg_ne_zero.mpr hr0)]
    · have hαs : α s = T.symm (hyperbolaModel r s) := by rw [← hEq s hs, T.symm_apply_apply]
      have hcomb := affineEquiv_apply_eq_comb T.symm (hyperbolaModel r s)
      rw [← hαs] at hcomb
      have hre : α s = q₀ + Real.sinh (Real.sqrt (-r) * s) • v₁ +
          Real.cosh (Real.sqrt (-r) * s) • v₂ := by
        rw [hcomb]
        simp only [hyperbolaModel_apply_zero, hyperbolaModel_apply_one, v₁, v₂, smul_smul,
          show Real.sinh (Real.sqrt (-r) * s) * (1 / Real.sqrt (-r)) =
            Real.sinh (Real.sqrt (-r) * s) / Real.sqrt (-r) by ring,
          show Real.cosh (Real.sqrt (-r) * s) * (-1 / r) =
            -Real.cosh (Real.sqrt (-r) * s) / r by ring]
        rfl
      simpa [Function.comp_apply, map_add, map_smul] using congrArg finTwoToEuclid hre

/-- `parabolaModel` is parametrized by equiaffine arc-length on `ℝ` with curvature `0`. -/
theorem real_spec_parabolaModel :
    Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ parabolaModel) univ ∧
      ∀ s ∈ (univ : Set ℝ),
        Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ parabolaModel) s = 0 :=
  (exists_equiaffineMap_parabolaModel_iff univ_nonempty isOpen_univ convex_univ
    (fun _ _ ↦ contDiff_parabolaModel.contDiffAt.of_le (by simp))).mpr
    ⟨AffineEquiv.refl ℝ (Fin 2 → ℝ), by rw [isEquiaffineMap_iff]; simp, fun _ _ ↦ rfl⟩

/-- `ellipseModel r` ($r > 0$) is parametrized by equiaffine arc-length on `ℝ` with curvature `r`.
-/
theorem real_spec_ellipseModel {r : ℝ} (hr : 0 < r) :
    Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ ellipseModel r) univ ∧
      ∀ s ∈ (univ : Set ℝ),
        Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ ellipseModel r) s = r :=
  (exists_equiaffineMap_ellipseModel_iff univ_nonempty isOpen_univ convex_univ
    (fun _ _ ↦ (contDiff_ellipseModel r).contDiffAt.of_le (by simp)) hr).mpr
    ⟨AffineEquiv.refl ℝ (Fin 2 → ℝ), by rw [isEquiaffineMap_iff]; simp, fun _ _ ↦ rfl⟩

/-- `hyperbolaModel r` ($r < 0$) is parametrized by equiaffine arc-length on `ℝ` with curvature `r`.
-/
theorem real_spec_hyperbolaModel {r : ℝ} (hr : r < 0) :
    Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ hyperbolaModel r) univ ∧
      ∀ s ∈ (univ : Set ℝ),
        Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ hyperbolaModel r) s = r :=
  (exists_equiaffineMap_hyperbolaModel_iff univ_nonempty isOpen_univ convex_univ
    (fun _ _ ↦ (contDiff_hyperbolaModel r).contDiffAt.of_le (by simp)) hr).mpr
    ⟨AffineEquiv.refl ℝ (Fin 2 → ℝ), by rw [isEquiaffineMap_iff]; simp, fun _ _ ↦ rfl⟩

end RealBlaschkeConics

/-! ### 3. Non-degeneracy Does Not Suffice for Dual Equiaffine Arc-Length Reparametrization -/

section NondegenerateRemark

/-- In the dual affine plane $\mathbb{D}^2$, non-degeneracy is necessary but not sufficient for
the existence of an equiaffine arc-length reparametrization: the smooth curve
$\gamma(t) = (t, t^2/2) + \varepsilon (t, 0)$ is non-degenerate on $\mathbb{R}$ yet violates the
reparametrization condition $(\alpha', \beta'') + (\beta', \alpha'') = 0$. -/
theorem remark_eqarc_nondegenerate_not_sufficient :
    ∃ γ : ℝ → Fin 2 → DualNumber ℝ,
      ContDiff ℝ ⊤ γ ∧
      IsDualEquiaffineNondegenerate γ univ ∧
      ∀ (J : Set ℝ) (ψ : ℝ → ℝ), Set.SurjOn ψ J univ →
        (∀ s ∈ J, ContDiffAt ℝ 2 ψ s) → ¬ IsDualEquiaffineArcLengthOn (γ ∘ ψ) J := by
  let γ : ℝ → Fin 2 → DualNumber ℝ := fun t ↦ dualVecMk (parabolaModel t) ![t, 0]
  have hγ_cd : ContDiff ℝ ⊤ γ := by
    have h : γ = fun t ↦ dualVecInlCLM (parabolaModel t) + dualVecInrCLM ![t, 0] :=
      funext fun t ↦ dualVecMk_eq_inl_add_inr _ _
    exact h ▸ (dualVecInlCLM.contDiff.comp contDiff_parabolaModel).add
      (dualVecInrCLM.contDiff.comp (contDiff_fin2 contDiff_id contDiff_const))
  have hβ1 : deriv (dualVecDual ∘ γ) = fun _ ↦ ![1, 0] :=
    deriv_fin2 (fun u ↦ hasDerivAt_id' u) (fun u ↦ hasDerivAt_const u (0 : ℝ))
  have hβ2 : deriv (deriv (dualVecDual ∘ γ)) = fun _ ↦ ![0, 0] := by
    rw [hβ1]
    exact deriv_fin2 (fun u ↦ hasDerivAt_const u (1 : ℝ)) (fun u ↦ hasDerivAt_const u (0 : ℝ))
  have hα_eq : dualVecReal ∘ γ = parabolaModel := rfl
  refine ⟨γ, hγ_cd, fun t _ ↦ ⟨hγ_cd.contDiffAt.of_le (by simp), ?_⟩,
    fun J ψ hsurj hψ harc ↦ ?_⟩
  · rw [hα_eq, deriv2_parabolaModel, deriv_parabolaModel]
    simp [det2_apply]
  · have hcond := dualArcLength_reparam_condition_of_reparam
      (fun t _ ↦ hγ_cd.contDiffAt.of_le (by simp)) hsurj hψ harc 0 (mem_univ 0)
    rw [hα_eq, deriv2_parabolaModel, deriv_parabolaModel, hβ2, hβ1] at hcond
    norm_num [det2_apply] at hcond

end NondegenerateRemark

/-! ### 4. Third-Order Constant-Coefficient ODE Solvers on Open Convex Intervals -/

section ThirdOrderODEs

private lemma contDiffAt_deriv_facts {y : ℝ → ℝ} {s : ℝ} (hy : ContDiffAt ℝ 3 y s) :
    HasDerivAt y (deriv y s) s ∧
    HasDerivAt (deriv y) (deriv (deriv y) s) s ∧
    HasDerivAt (deriv (deriv y)) (deriv (deriv (deriv y)) s) s :=
  ⟨((hy.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero).hasDerivAt,
   ((hy.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt,
   (((hy.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
     (by norm_num)).differentiableAt one_ne_zero).hasDerivAt⟩

/-- Characterization of `C^3` solutions to $y''' = 2 m$ on a nonempty open convex set $I$. -/
theorem ode_third_deriv_eq_const_iff {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {y : ℝ → ℝ} (hy : ∀ s ∈ I, ContDiffAt ℝ 3 y s) (m : ℝ) :
    (∀ s ∈ I, deriv (deriv (deriv y)) s = 2 * m) ↔
      ∃ a₂ a₁ a₀ : ℝ, ∀ s ∈ I, y s = (m / 3) * s ^ 3 + a₂ * s ^ 2 + a₁ * s + a₀ := by
  constructor
  · intro hode
    obtain ⟨t₀, ht₀⟩ := hI_ne
    let F₂ : ℝ → ℝ := fun s ↦ deriv (deriv y) s - 2 * m * s
    have hF₂ : ∀ s ∈ I, F₂ s = F₂ t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦ by
        have hd := (contDiffAt_deriv_facts (hy r hr)).2.2.sub
          ((hasDerivAt_id' r).const_mul (2 * m))
        exact hd.congr_deriv (by rw [hode r hr]; ring)) hs ht₀
    let a₂ : ℝ := F₂ t₀ / 2
    have hy2 : ∀ s ∈ I, deriv (deriv y) s = 2 * m * s + 2 * a₂ := fun s hs ↦ by
      have := hF₂ s hs; dsimp only [F₂, a₂] at this ⊢; linarith
    let F₁ : ℝ → ℝ := fun s ↦ deriv y s - m * s ^ 2 - 2 * a₂ * s
    have hF₁ : ∀ s ∈ I, F₁ s = F₁ t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦ by
        have hd := ((contDiffAt_deriv_facts (hy r hr)).2.1.sub
          ((hasDerivAt_pow 2 r).const_mul m)).sub
          ((hasDerivAt_id' r).const_mul (2 * a₂))
        exact hd.congr_deriv (by rw [hy2 r hr]; ring)) hs ht₀
    let a₁ : ℝ := F₁ t₀
    have hy1 : ∀ s ∈ I, deriv y s = m * s ^ 2 + 2 * a₂ * s + a₁ := fun s hs ↦ by
      have := hF₁ s hs; dsimp only [F₁, a₁] at this ⊢; linarith
    let F₀ : ℝ → ℝ := fun s ↦ y s - (m / 3) * s ^ 3 - a₂ * s ^ 2 - a₁ * s
    have hF₀ : ∀ s ∈ I, F₀ s = F₀ t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦ by
        have hd := (((contDiffAt_deriv_facts (hy r hr)).1.sub
          ((hasDerivAt_pow 3 r).const_mul (m / 3))).sub
          ((hasDerivAt_pow 2 r).const_mul a₂)).sub
          ((hasDerivAt_id' r).const_mul a₁)
        exact hd.congr_deriv (by rw [hy1 r hr]; ring)) hs ht₀
    refine ⟨a₂, a₁, F₀ t₀, fun s hs ↦ ?_⟩
    have := hF₀ s hs; dsimp only [F₀] at this ⊢; linarith
  · rintro ⟨a₂, a₁, a₀, hEq⟩ s hs
    let P : ℝ → ℝ := fun u ↦ (m / 3) * u ^ 3 + a₂ * u ^ 2 + a₁ * u + a₀
    have h1 : deriv P = fun u ↦ m * u ^ 2 + 2 * a₂ * u + a₁ := funext fun u ↦
      ((((((hasDerivAt_pow 3 u).const_mul (m / 3)).add
        ((hasDerivAt_pow 2 u).const_mul a₂)).add
        ((hasDerivAt_id' u).const_mul a₁)).add_const a₀).congr_deriv (by ring)).deriv
    have h2 : deriv (deriv P) = fun u ↦ 2 * m * u + 2 * a₂ := by
      rw [h1]; exact funext fun u ↦
        (((((hasDerivAt_pow 2 u).const_mul m).add
          ((hasDerivAt_id' u).const_mul (2 * a₂))).add_const a₁).congr_deriv (by ring)).deriv
    have h3 : deriv (deriv (deriv P)) = fun _ ↦ 2 * m := by
      rw [h2]; exact funext fun u ↦
        ((((hasDerivAt_id' u).const_mul (2 * m)).add_const (2 * a₂)).congr_deriv (by ring)).deriv
    have he1 := eqOn_open_deriv hI_open hEq
    have he2 := eqOn_open_deriv hI_open he1
    have he3 := eqOn_open_deriv hI_open he2
    rw [he3 hs, h3]

/-- Characterization of `C^3` solutions to $y''' + 4 r y' = 2 m$ for $r > 0$ on a nonempty open
convex set $I$. -/
theorem ode_third_deriv_add_four_mul_iff {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {y : ℝ → ℝ} (hy : ∀ s ∈ I, ContDiffAt ℝ 3 y s) {r : ℝ} (hr : 0 < r) (m : ℝ) :
    (∀ s ∈ I, deriv (deriv (deriv y)) s + 4 * r * deriv y s = 2 * m) ↔
      ∃ c₀ c₁ c₂ : ℝ, ∀ s ∈ I,
        y s = (m / (2 * r)) * s + c₂ - c₀ * Real.cos (2 * Real.sqrt r * s) -
          c₁ * Real.sin (2 * Real.sqrt r * s) := by
  let Ω : ℝ := 2 * Real.sqrt r
  have hΩpos : 0 < Ω := by positivity
  have hΩne : Ω ≠ 0 := hΩpos.ne'
  have hΩsq : Ω ^ 2 = 4 * r := by dsimp only [Ω]; rw [mul_pow, Real.sq_sqrt hr.le]; ring
  have hr0 : r ≠ 0 := hr.ne'
  constructor
  · intro hode
    obtain ⟨t₀, ht₀⟩ := hI_ne
    let H : ℝ → ℝ := fun s ↦ deriv (deriv y) s + 4 * r * y s - 2 * m * s
    have hH : ∀ s ∈ I, H s = H t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun u hu ↦ by
        obtain ⟨hd0, -, hd2⟩ := contDiffAt_deriv_facts (hy u hu)
        have hd := (hd2.add (hd0.const_mul (4 * r))).sub ((hasDerivAt_id' u).const_mul (2 * m))
        exact hd.congr_deriv (by linarith [hode u hu])) hs ht₀
    let c₂ : ℝ := H t₀ / (4 * r)
    let u : ℝ → ℝ := fun s ↦ y s - (m / (2 * r)) * s - c₂
    have hu_d0 : ∀ s ∈ I, HasDerivAt u (deriv y s - m / (2 * r)) s := fun s hs ↦
      (((contDiffAt_deriv_facts (hy s hs)).1.sub
        (((hasDerivAt_id' s).const_mul (m / (2 * r))).congr_deriv (by ring))).sub_const c₂)
    have hu_d1 : ∀ s ∈ I, HasDerivAt (fun t ↦ deriv y t - m / (2 * r))
        (-Ω ^ 2 * u s) s := fun s hs ↦ by
      refine ((contDiffAt_deriv_facts (hy s hs)).2.1.sub_const (m / (2 * r))).congr_deriv ?_
      have hHs : deriv (deriv y) s + 4 * r * y s - 2 * m * s = 4 * r * c₂ := by
        rw [show deriv (deriv y) s + 4 * r * y s - 2 * m * s = H s from rfl, hH s hs]
        dsimp only [c₂]; field_simp
      dsimp only [u]; rw [hΩsq]; field_simp at hHs ⊢; linarith
    let A : ℝ → ℝ := fun s ↦
      u s * Real.cos (Ω * s) - ((deriv y s - m / (2 * r)) / Ω) * Real.sin (Ω * s)
    let B : ℝ → ℝ := fun s ↦
      u s * Real.sin (Ω * s) + ((deriv y s - m / (2 * r)) / Ω) * Real.cos (Ω * s)
    have hA : ∀ s ∈ I, A s = A t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun v hv ↦ by
        have hd := ((hu_d0 v hv).mul (hasDerivAt_cos_mul Ω v)).sub
          (((hu_d1 v hv).div_const Ω).mul (hasDerivAt_sin_mul Ω v))
        exact hd.congr_deriv (by field_simp; ring)) hs ht₀
    have hB : ∀ s ∈ I, B s = B t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun v hv ↦ by
        have hd := ((hu_d0 v hv).mul (hasDerivAt_sin_mul Ω v)).add
          (((hu_d1 v hv).div_const Ω).mul (hasDerivAt_cos_mul Ω v))
        exact hd.congr_deriv (by field_simp; ring)) hs ht₀
    refine ⟨-A t₀, -B t₀, c₂, fun s hs ↦ ?_⟩
    have hcomb : A s * Real.cos (Ω * s) + B s * Real.sin (Ω * s) = u s := by
      dsimp only [A, B]
      linear_combination u s * Real.cos_sq_add_sin_sq (Ω * s)
    rw [hA s hs, hB s hs] at hcomb
    dsimp only [u, Ω] at hcomb ⊢; linarith
  · rintro ⟨c₀, c₁, c₂, hEq⟩ s hs
    let P : ℝ → ℝ := fun v ↦
      (m / (2 * r)) * v + c₂ - c₀ * Real.cos (Ω * v) - c₁ * Real.sin (Ω * v)
    have h1 : deriv P = fun v ↦
        m / (2 * r) + Ω * c₀ * Real.sin (Ω * v) - Ω * c₁ * Real.cos (Ω * v) := funext fun v ↦
      ((((((hasDerivAt_id' v).const_mul (m / (2 * r))).add_const c₂).sub
        ((hasDerivAt_cos_mul Ω v).const_mul c₀)).sub
        ((hasDerivAt_sin_mul Ω v).const_mul c₁)).congr_deriv (by ring)).deriv
    have h2 : deriv (deriv P) = fun v ↦
        Ω ^ 2 * c₀ * Real.cos (Ω * v) + Ω ^ 2 * c₁ * Real.sin (Ω * v) := by
      rw [h1]; exact funext fun v ↦
        ((((hasDerivAt_const v (m / (2 * r))).add
          ((hasDerivAt_sin_mul Ω v).const_mul (Ω * c₀))).sub
          ((hasDerivAt_cos_mul Ω v).const_mul (Ω * c₁))).congr_deriv (by ring)).deriv
    have h3 : deriv (deriv (deriv P)) = fun v ↦
        -(Ω ^ 3) * c₀ * Real.sin (Ω * v) + Ω ^ 3 * c₁ * Real.cos (Ω * v) := by
      rw [h2]; exact funext fun v ↦
        ((((hasDerivAt_cos_mul Ω v).const_mul (Ω ^ 2 * c₀)).add
          ((hasDerivAt_sin_mul Ω v).const_mul (Ω ^ 2 * c₁))).congr_deriv (by ring)).deriv
    have he1 := eqOn_open_deriv hI_open hEq
    have he2 := eqOn_open_deriv hI_open he1
    have he3 := eqOn_open_deriv hI_open he2
    rw [he3 hs, he1 hs, h3, h1]
    have h4r : 4 * r = Ω ^ 2 := hΩsq.symm
    have hmul : 4 * r * (m / (2 * r)) = 2 * m := by field_simp; ring
    linear_combination hmul + (Ω * c₀ * Real.sin (Ω * s) - Ω * c₁ * Real.cos (Ω * s)) * h4r

/-- Characterization of `C^3` solutions to $y''' + 4 r y' = 2 m$ for $r < 0$ on a nonempty open
convex set $I$. -/
theorem ode_third_deriv_sub_four_mul_iff {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {y : ℝ → ℝ} (hy : ∀ s ∈ I, ContDiffAt ℝ 3 y s) {r : ℝ} (hr : r < 0) (m : ℝ) :
    (∀ s ∈ I, deriv (deriv (deriv y)) s + 4 * r * deriv y s = 2 * m) ↔
      ∃ c₀ c₁ c₂ : ℝ, ∀ s ∈ I,
        y s = (m / (2 * r)) * s + c₂ - c₀ * Real.cosh (2 * Real.sqrt (-r) * s) -
          c₁ * Real.sinh (2 * Real.sqrt (-r) * s) := by
  let Ω : ℝ := 2 * Real.sqrt (-r)
  have hΩpos : 0 < Ω := by have : 0 < -r := neg_pos.mpr hr; positivity
  have hΩne : Ω ≠ 0 := hΩpos.ne'
  have hΩsq : Ω ^ 2 = -4 * r := by
    dsimp only [Ω]; rw [mul_pow, Real.sq_sqrt (neg_nonneg.mpr hr.le)]; ring
  have hr0 : r ≠ 0 := hr.ne
  constructor
  · intro hode
    obtain ⟨t₀, ht₀⟩ := hI_ne
    let H : ℝ → ℝ := fun s ↦ deriv (deriv y) s + 4 * r * y s - 2 * m * s
    have hH : ∀ s ∈ I, H s = H t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun u hu ↦ by
        obtain ⟨hd0, -, hd2⟩ := contDiffAt_deriv_facts (hy u hu)
        have hd := (hd2.add (hd0.const_mul (4 * r))).sub ((hasDerivAt_id' u).const_mul (2 * m))
        exact hd.congr_deriv (by linarith [hode u hu])) hs ht₀
    let c₂ : ℝ := H t₀ / (4 * r)
    let u : ℝ → ℝ := fun s ↦ y s - (m / (2 * r)) * s - c₂
    have hu_d0 : ∀ s ∈ I, HasDerivAt u (deriv y s - m / (2 * r)) s := fun s hs ↦
      (((contDiffAt_deriv_facts (hy s hs)).1.sub
        (((hasDerivAt_id' s).const_mul (m / (2 * r))).congr_deriv (by ring))).sub_const c₂)
    have hu_d1 : ∀ s ∈ I, HasDerivAt (fun t ↦ deriv y t - m / (2 * r))
        (Ω ^ 2 * u s) s := fun s hs ↦ by
      refine ((contDiffAt_deriv_facts (hy s hs)).2.1.sub_const (m / (2 * r))).congr_deriv ?_
      have hHs : deriv (deriv y) s + 4 * r * y s - 2 * m * s = 4 * r * c₂ := by
        rw [show deriv (deriv y) s + 4 * r * y s - 2 * m * s = H s from rfl, hH s hs]
        dsimp only [c₂]; field_simp
      dsimp only [u]; rw [hΩsq]; field_simp at hHs ⊢; linarith
    let A : ℝ → ℝ := fun s ↦
      u s * Real.cosh (Ω * s) - ((deriv y s - m / (2 * r)) / Ω) * Real.sinh (Ω * s)
    let B : ℝ → ℝ := fun s ↦
      -u s * Real.sinh (Ω * s) + ((deriv y s - m / (2 * r)) / Ω) * Real.cosh (Ω * s)
    have hA : ∀ s ∈ I, A s = A t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun v hv ↦ by
        have hd := ((hu_d0 v hv).mul (hasDerivAt_cosh_mul Ω v)).sub
          (((hu_d1 v hv).div_const Ω).mul (hasDerivAt_sinh_mul Ω v))
        exact hd.congr_deriv (by field_simp; ring)) hs ht₀
    have hB : ∀ s ∈ I, B s = B t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun v hv ↦ by
        have hd := ((hu_d0 v hv).neg.mul (hasDerivAt_sinh_mul Ω v)).add
          (((hu_d1 v hv).div_const Ω).mul (hasDerivAt_cosh_mul Ω v))
        exact hd.congr_deriv (by simp only [Pi.neg_apply]; field_simp; ring)) hs ht₀
    refine ⟨-A t₀, -B t₀, c₂, fun s hs ↦ ?_⟩
    have hcomb : A s * Real.cosh (Ω * s) + B s * Real.sinh (Ω * s) = u s := by
      dsimp only [A, B]
      linear_combination u s * Real.cosh_sq_sub_sinh_sq (Ω * s)
    rw [hA s hs, hB s hs] at hcomb
    dsimp only [u, Ω] at hcomb ⊢; linarith
  · rintro ⟨c₀, c₁, c₂, hEq⟩ s hs
    let P : ℝ → ℝ := fun v ↦
      (m / (2 * r)) * v + c₂ - c₀ * Real.cosh (Ω * v) - c₁ * Real.sinh (Ω * v)
    have h1 : deriv P = fun v ↦
        m / (2 * r) - Ω * c₀ * Real.sinh (Ω * v) - Ω * c₁ * Real.cosh (Ω * v) := funext fun v ↦
      ((((((hasDerivAt_id' v).const_mul (m / (2 * r))).add_const c₂).sub
        ((hasDerivAt_cosh_mul Ω v).const_mul c₀)).sub
        ((hasDerivAt_sinh_mul Ω v).const_mul c₁)).congr_deriv (by ring)).deriv
    have h2 : deriv (deriv P) = fun v ↦
        -(Ω ^ 2) * c₀ * Real.cosh (Ω * v) - Ω ^ 2 * c₁ * Real.sinh (Ω * v) := by
      rw [h1]; exact funext fun v ↦
        ((((hasDerivAt_const v (m / (2 * r))).sub
          ((hasDerivAt_sinh_mul Ω v).const_mul (Ω * c₀))).sub
          ((hasDerivAt_cosh_mul Ω v).const_mul (Ω * c₁))).congr_deriv (by ring)).deriv
    have h3 : deriv (deriv (deriv P)) = fun v ↦
        -(Ω ^ 3) * c₀ * Real.sinh (Ω * v) - Ω ^ 3 * c₁ * Real.cosh (Ω * v) := by
      rw [h2]; exact funext fun v ↦
        ((((hasDerivAt_cosh_mul Ω v).const_mul (-(Ω ^ 2) * c₀)).sub
          ((hasDerivAt_sinh_mul Ω v).const_mul (Ω ^ 2 * c₁))).congr_deriv (by ring)).deriv
    have he1 := eqOn_open_deriv hI_open hEq
    have he2 := eqOn_open_deriv hI_open he1
    have he3 := eqOn_open_deriv hI_open he2
    rw [he3 hs, he1 hs, h3, h1]
    have h4r : 4 * r = -(Ω ^ 2) := by linarith
    have hmul : 4 * r * (m / (2 * r)) = 2 * m := by field_simp; ring
    linear_combination hmul + (-(Ω * c₀ * Real.sinh (Ω * s)) - Ω * c₁ * Real.cosh (Ω * s)) * h4r

end ThirdOrderODEs

end Papers.arxiv_2512_01593
