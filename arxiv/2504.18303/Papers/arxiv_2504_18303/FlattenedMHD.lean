module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2504_18303.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coordinate Flattening Diffeomorphism and Flattened Compressible MHD System

This module formalizes the free-boundary flattening coordinate change, the global $C^\infty$
diffeomorphism onto the moving fluid domains, and the flattened compressible inviscid MHD system
and pullback equivalence from Subsection 1.2 of Binqiang Xie, Yueyang Feng, and Ying Zhang,
*"The stability of current vortex sheets with transverse magnetic field"*, `arXiv:2504.18303v1`,
under standard Lean axioms.

## Main declarations

- **Cutoff extension and global flattening diffeomorphism**:
  `frontExtension`, `flatteningMap`, `frontExtension_of_abs_le`,
  `frontExtension_of_mem_flatInterface`, `partialDeriv3_frontExtension`,
  `partialDeriv3_frontExtension_of_abs_lt`, `abs_partialDeriv3_frontExtension_le`,
  `contDiff_frontExtension`, `contDiff_uncurry_frontExtension`, `contDiff_flatteningMap`,
  `one_third_le_one_add_partialDeriv3_frontExtension`,
  `two_thirds_le_one_add_partialDeriv3_frontExtension`, `bijective_flatteningMap`,
  `flatteningHomeomorph`, `contDiff_flatteningHomeomorph_symm`,
  `flatteningMap_diffeomorphism`, `flatteningMap_diffeomorphism_of_lt_one`,
  `flatteningMap_diffeomorphism_shortTime`.
- **Jacobian, flattened differential operators, and pullback equivalence**:
  `flatteningJacobian`, `jacobianMatrix`, `det_jacobianMatrix`, `invJacobianMatrix`,
  `jacobianMatrix_mul_invJacobianMatrix`, `invJacobianMatrix_mul_jacobianMatrix`,
  `flattenedGrad`, `flattenedDiv`, `flattenedLaplacian`, `modifiedMag`, `modifiedVel`,
  `flatteningPullback`, `flatteningJacobian_frontExtension_flatInterface`,
  `modifiedMag_two_flatInterface`, `modifiedMag_two_flatInterface_eq_zero`,
  `modifiedVel_two_flatInterface`, `modifiedVel_two_flatInterface_eq_zero`,
  `IsFlattenedMHDSolutionOn`, `SatisfiesFlattenedKHBoundary`,
  `isFlattenedMHDSolutionOn_pullback_iff`, `satisfiesFlattenedKHBoundary_pullback_iff`,
  `flattenedMHD_of_logDensityMHD`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Subsection 1.2 (`(1.17)`–`(1.20)` and Lemma 1.1): `frontExtension`, `flatteningMap`,
  `flatteningHomeomorph`, `flatteningMap_diffeomorphism`,
  `flatteningMap_diffeomorphism_of_lt_one`, `flatteningMap_diffeomorphism_shortTime`.
- Equations `(1.21)`–`(1.24)`: `flatteningJacobian`, `jacobianMatrix`, `invJacobianMatrix`,
  `flattenedGrad`, `flattenedDiv`, `flattenedLaplacian`, `modifiedMag`, `modifiedVel`,
  `flatteningPullback`, `IsFlattenedMHDSolutionOn`, `SatisfiesFlattenedKHBoundary`,
  `flattenedMHD_of_logDensityMHD`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2504_18303

open Filter Set
open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma vec3_eq_sum' (x : E3) :
    x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
      x 2 • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp

private lemma inner_eq_coord_sum' (u v : E3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma hasFDerivAt_coord3 {V : E3 → E3} {x : E3} (hV : DifferentiableAt ℝ V x) (i : Fin 3) :
    HasFDerivAt (fun y ↦ V y i) ((EuclideanSpace.proj i).comp (fderiv ℝ V x)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hV.hasFDerivAt

private lemma fderiv_coord3_apply {V : E3 → E3} {x w : E3} (hV : DifferentiableAt ℝ V x)
    (i : Fin 3) : fderiv ℝ (fun y ↦ V y i) x w = fderiv ℝ V x w i :=
  DFunLike.congr_fun (hasFDerivAt_coord3 hV i).fderiv w

private lemma hasDerivAt_time_of_uncurry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : ℝ → E → F} {t : ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)) :
    HasDerivAt (fun s ↦ Φ s x) (fderiv ℝ (Function.uncurry Φ) (t, x) (1, 0)) t := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact HasFDerivAt.comp_hasDerivAt t hΦ.hasFDerivAt hp

private lemma hasFDerivAt_space_of_uncurry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : ℝ → E → F} {t : ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)) :
    HasFDerivAt (Φ t)
      ((fderiv ℝ (Function.uncurry Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
  hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

private lemma deriv_comp_spacetime {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : ℝ → E → F} {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, γ t)) (hγ : HasDerivAt γ γ' t) :
    deriv (fun s ↦ Φ s (γ s)) t = deriv (fun s ↦ Φ s (γ t)) t + fderiv ℝ (Φ t) (γ t) γ' := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, γ s)) (1, γ') t := (hasDerivAt_id t).prodMk hγ
  have hcomp : HasDerivAt ((Function.uncurry Φ) ∘ fun s ↦ (s, γ s))
      (fderiv ℝ (Function.uncurry Φ) (t, γ t) (1, γ')) t :=
    HasFDerivAt.comp_hasDerivAt t hΦ.hasFDerivAt hp
  change HasDerivAt (fun s ↦ Φ s (γ s)) _ t at hcomp
  rw [hcomp.deriv, (hasDerivAt_time_of_uncurry hΦ).deriv, (hasFDerivAt_space_of_uncurry hΦ).fderiv,
    show ((1 : ℝ), γ') = (1, 0) + (0, γ') by simp, map_add]
  rfl

private lemma bijOn_of_bijective_iff {α β : Type*} {F : α → β} {s : Set α} {u : Set β}
    (hF : Function.Bijective F) (hiff : ∀ x, F x ∈ u ↔ x ∈ s) : Set.BijOn F s u :=
  ⟨fun x hx ↦ (hiff x).mpr hx, hF.injective.injOn, fun y hy ↦ by
    obtain ⟨x, rfl⟩ := hF.surjective y; exact ⟨x, (hiff x).mp hy, rfl⟩⟩

/-! ### 1. Cutoff Extension and Global Flattening Diffeomorphism -/

/-- Smooth normal-cutoff extension $\psi(t, x) = \chi\!\left(\frac{x_3}{3(1 + a)}\right) f(t, x')$
extending the free-surface graph height from the flat interface to $\mathbb{R}^3$. -/
def frontExtension (χ : ℝ → ℝ) (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  χ (x 2 / (3 * (1 + a))) * f t (tangentialProj x)

/-- Coordinate-flattening map $\Psi(t, x) = (x_1, x_2, x_3 + \psi(t, x))$ mapping fixed half-spaces
onto the moving fluid domains $\Omega^\pm(t)$. -/
def flatteningMap (χ : ℝ → ℝ) (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (x 0) (x 1) (x 2 + frontExtension χ a f t x)

lemma frontExtension_def (χ : ℝ → ℝ) (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    frontExtension χ a f t x = χ (x 2 / (3 * (1 + a))) * f t (tangentialProj x) := rfl
@[simp, grind =] lemma frontExtension_apply (χ : ℝ → ℝ) (a : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    frontExtension χ a f t x = χ (x 2 / (3 * (1 + a))) * f t (tangentialProj x) := rfl
lemma frontExtension_zero (χ : ℝ → ℝ) (a : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    frontExtension χ a 0 t x = 0 := by simp [frontExtension]

lemma flatteningMap_def (χ : ℝ → ℝ) (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningMap χ a f t x = vec3 (x 0) (x 1) (x 2 + frontExtension χ a f t x) := rfl
@[simp, grind =] lemma flatteningMap_zero (χ : ℝ → ℝ) (a : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningMap χ a f t x 0 = x 0 := rfl
@[simp, grind =] lemma flatteningMap_one (χ : ℝ → ℝ) (a : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningMap χ a f t x 1 = x 1 := rfl
@[simp, grind =] lemma flatteningMap_two (χ : ℝ → ℝ) (a : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningMap χ a f t x 2 = x 2 + frontExtension χ a f t x := rfl
@[simp, grind =] lemma tangentialProj_flatteningMap (χ : ℝ → ℝ) (a : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj (flatteningMap χ a f t x) = tangentialProj x := by ext i; fin_cases i <;> rfl
@[simp] lemma flatteningMap_zero_front (χ : ℝ → ℝ) (a : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : flatteningMap χ a 0 t x = x := by
  ext i; fin_cases i <;> simp [flatteningMap]

/-- On the slab $|x_3| \le 3(1 + a)$, `frontExtension` agrees with $f(t, x')$. -/
theorem frontExtension_of_abs_le {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : |x 2| ≤ 3 * (1 + a)) : frontExtension χ a f t x = f t (tangentialProj x) := by
  have hpos : 0 < 3 * (1 + a) := by linarith
  have hdiv : |x 2 / (3 * (1 + a))| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hx
  rw [frontExtension_def, hχ.2.2.2.1 _ hdiv, one_mul]

/-- Restriction of `frontExtension` to $\Gamma = \{x_3 = 0\}$ recovers $f$. -/
theorem frontExtension_of_mem_flatInterface {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ flatInterface) : frontExtension χ a f t x = f t (tangentialProj x) := by
  apply frontExtension_of_abs_le hχ ha; rw [mem_flatInterface.mp hx, abs_zero]; linarith

/-- Evaluation of `frontExtension` at $(x_1, x_2, 0)$ equals $f(t, x_1, x_2)$. -/
theorem frontExtension_vec3_zero {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t x₀ x₁ : ℝ) :
    frontExtension χ a f t (vec3 x₀ x₁ 0) = f t (vec2 x₀ x₁) := by
  simpa using frontExtension_of_mem_flatInterface hχ ha f t (x := vec3 x₀ x₁ 0) rfl

/-- Explicit formula for $\partial_3 \psi(t, x)$ of `frontExtension`. -/
theorem partialDeriv3_frontExtension {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv3 (frontExtension χ a f t) x =
      deriv χ (x 2 / (3 * (1 + a))) / (3 * (1 + a)) * f t (tangentialProj x) := by
  rw [partialDeriv3_def, partialDeriv_def]
  have hproj : ∀ s : ℝ,
      tangentialProj (x + s • EuclideanSpace.single 2 (1 : ℝ)) = tangentialProj x := fun s ↦ by
    ext i; fin_cases i <;> simp [tangentialProj_def]
  rw [show (fun s : ℝ ↦ frontExtension χ a f t (x + s • EuclideanSpace.single 2 1)) =
      fun s : ℝ ↦ χ ((x 2 + s) / (3 * (1 + a))) * f t (tangentialProj x) from
      funext fun s ↦ by simp [hproj s]]
  have hlin : HasDerivAt (fun s : ℝ ↦ (x 2 + s) / (3 * (1 + a))) (1 / (3 * (1 + a))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).div_const (3 * (1 + a))
  have hχd := (hχ.1.differentiable (by simp)).differentiableAt (x := (x 2 + 0) / (3 * (1 + a)))
  have hcomp : HasDerivAt (fun s : ℝ ↦ χ ((x 2 + s) / (3 * (1 + a))))
      (deriv χ ((x 2 + 0) / (3 * (1 + a))) * (1 / (3 * (1 + a)))) 0 :=
    HasDerivAt.comp 0 hχd.hasDerivAt hlin
  rw [(hcomp.mul_const (f t (tangentialProj x))).deriv, add_zero]; ring

/-- Vanishing of $\partial_3 \psi(t, x)$ on $|x_3| < 3(1 + a)$. -/
theorem partialDeriv3_frontExtension_of_abs_lt {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : |x 2| < 3 * (1 + a)) : partialDeriv3 (frontExtension χ a f t) x = 0 := by
  have hpos : 0 < 3 * (1 + a) := by linarith
  have hlt : |x 2 / (3 * (1 + a))| < 1 := by
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]; exact hx
  have hev : χ =ᶠ[𝓝 (x 2 / (3 * (1 + a)))] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with s hs
      using hχ.2.2.2.1 s hs.le
  rw [partialDeriv3_frontExtension hχ, hev.deriv_eq, deriv_const, zero_div, zero_mul]

/-- Vanishing of $\partial_3 \psi(t, x)$ on $\Gamma = \{x_3 = 0\}$. -/
theorem partialDeriv3_frontExtension_of_mem_flatInterface {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatInterface) :
    partialDeriv3 (frontExtension χ a f t) x = 0 := by
  apply partialDeriv3_frontExtension_of_abs_lt hχ ha
  rw [mem_flatInterface.mp hx, abs_zero]; linarith

/-- Vanishing of $\partial_3 \psi$ at $(x_1, x_2, 0)$. -/
theorem partialDeriv3_frontExtension_vec3_zero {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t x₀ x₁ : ℝ) : partialDeriv3 (frontExtension χ a f t) (vec3 x₀ x₁ 0) = 0 :=
  partialDeriv3_frontExtension_of_mem_flatInterface hχ ha f t rfl

/-- Pointwise gradient bound $|\partial_3 \psi(t, x)| \le \frac{|f(t, x')|}{3(1 + a)}$. -/
theorem abs_partialDeriv3_frontExtension_le {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    |partialDeriv3 (frontExtension χ a f t) x| ≤ |f t (tangentialProj x)| / (3 * (1 + a)) := by
  have hpos : 0 < 3 * (1 + a) := by linarith
  rw [partialDeriv3_frontExtension hχ, div_mul_eq_mul_div, abs_div, abs_mul, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) (hχ.2.2.2.2.2 _)) hpos.le

private lemma partialDeriv_castSucc_frontExtension_of_abs_le {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (i : Fin 2) (f : ℝ → E2 → ℝ) (t : ℝ) {x : E3}
    (hx : |x 2| ≤ 3 * (1 + a)) :
    partialDeriv i.castSucc (frontExtension χ a f t) x =
      tangentialPartial i (f t) (tangentialProj x) := by
  rw [partialDeriv_def, tangentialPartial_def]; congr 1; ext s
  have hz : |((x + s • EuclideanSpace.single i.castSucc (1 : ℝ)) : E3) 2| ≤ 3 * (1 + a) := by
    fin_cases i <;> simpa using hx
  rw [frontExtension_of_abs_le hχ ha f t hz]
  congr 1; ext j; fin_cases i <;> fin_cases j <;> simp [tangentialProj_def]

/-- On $|x_3| \le 3(1 + a)$, $\partial_1 \psi(t, x) = \partial_1 f(t, x')$. -/
theorem partialDeriv_zero_frontExtension_of_abs_le {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : |x 2| ≤ 3 * (1 + a)) :
    partialDeriv 0 (frontExtension χ a f t) x = tangentialPartial 0 (f t) (tangentialProj x) :=
  partialDeriv_castSucc_frontExtension_of_abs_le hχ ha 0 f t hx

/-- On $|x_3| \le 3(1 + a)$, $\partial_2 \psi(t, x) = \partial_2 f(t, x')$. -/
theorem partialDeriv_one_frontExtension_of_abs_le {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : |x 2| ≤ 3 * (1 + a)) :
    partialDeriv 1 (frontExtension χ a f t) x = tangentialPartial 1 (f t) (tangentialProj x) :=
  partialDeriv_castSucc_frontExtension_of_abs_le hχ ha 1 f t hx

/-- Spatial smoothness of `frontExtension` inherited from `f t`. -/
theorem contDiff_frontExtension {χ : ℝ → ℝ} {a : ℝ} {n : WithTop ℕ∞} (hχ : IsAdmissibleCutoff χ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} (hf : ContDiff ℝ n (f t))
    (hn : n ≤ ∞ := by simp) : ContDiff ℝ n (frontExtension χ a f t) :=
  ((hχ.1.of_le hn).comp ((contDiff_piLp_apply 2 (i := 2)).div_const (3 * (1 + a)))).mul
    (hf.comp contDiff_tangentialProj)

/-- Space-time smoothness of `frontExtension` inherited from `Function.uncurry f`. -/
theorem contDiff_uncurry_frontExtension {χ : ℝ → ℝ} {a : ℝ} {n : WithTop ℕ∞}
    (hχ : IsAdmissibleCutoff χ) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : n ≤ ∞ := by simp) :
    ContDiff ℝ n (Function.uncurry (frontExtension χ a f)) :=
  ((hχ.1.of_le hn).comp
    (((contDiff_piLp_apply 2 (i := 2)).comp contDiff_snd).div_const (3 * (1 + a)))).mul
    (hf.comp (contDiff_fst.prodMk (contDiff_tangentialProj.comp contDiff_snd)))

/-- Spatial smoothness of `flatteningMap` inherited from `f t`. -/
theorem contDiff_flatteningMap {χ : ℝ → ℝ} {a : ℝ} {n : WithTop ℕ∞} (hχ : IsAdmissibleCutoff χ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} (hf : ContDiff ℝ n (f t))
    (hn : n ≤ ∞ := by simp) : ContDiff ℝ n (flatteningMap χ a f t) := by
  refine contDiff_piLp' 2 fun i ↦ ?_; fin_cases i
  · exact contDiff_piLp_apply 2 (i := 0)
  · exact contDiff_piLp_apply 2 (i := 1)
  · exact (contDiff_piLp_apply 2 (i := 2)).add (contDiff_frontExtension hχ hf hn)

/-- Lower bound $\frac{1}{3} \le 1 + \partial_3 \psi(t, x)$ when $|f(t, x')| \le 2(1 + a)$. -/
theorem one_third_le_one_add_partialDeriv3_frontExtension {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    (hf : ∀ x', |f t x'| ≤ 2 * (1 + a)) (x : EuclideanSpace ℝ (Fin 3)) :
    1 / 3 ≤ 1 + partialDeriv3 (frontExtension χ a f t) x := by
  have hpos : 0 < 3 * (1 + a) := by linarith
  have h23 : |f t (tangentialProj x)| / (3 * (1 + a)) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith [hf (tangentialProj x)]
  linarith [(abs_le.mp ((abs_partialDeriv3_frontExtension_le hχ ha f t x).trans h23)).1]

/-- Sharper lower bound $\frac{2}{3} \le 1 + \partial_3 \psi(t, x)$ when $|f(t, x')| \le 1 + a$. -/
theorem two_thirds_le_one_add_partialDeriv3_frontExtension {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    (hf : ∀ x', |f t x'| ≤ 1 + a) (x : EuclideanSpace ℝ (Fin 3)) :
    2 / 3 ≤ 1 + partialDeriv3 (frontExtension χ a f t) x := by
  have hpos : 0 < 3 * (1 + a) := by linarith
  have h13 : |f t (tangentialProj x)| / (3 * (1 + a)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith [hf (tangentialProj x)]
  linarith [(abs_le.mp ((abs_partialDeriv3_frontExtension_le hχ ha f t x).trans h13)).1]

private lemma strictMono_verticalFiber {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) {y₀ : ℝ} (hy₀ : |y₀| ≤ 2 * (1 + a)) :
    StrictMono (fun z : ℝ ↦ z + χ (z / (3 * (1 + a))) * y₀) := by
  have hpos : 0 < 3 * (1 + a) := by linarith
  let q : ℝ → ℝ := fun z ↦ χ (z / (3 * (1 + a))) * y₀
  have hqd : ∀ z ∈ (univ : Set ℝ), HasDerivWithinAt q
      ((deriv χ (z / (3 * (1 + a))) * (1 / (3 * (1 + a)))) * y₀) univ z := fun z _ ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ z / (3 * (1 + a))) (1 / (3 * (1 + a))) z := by
      simpa using (hasDerivAt_id z).div_const (3 * (1 + a))
    have hχd := (hχ.1.differentiable (by simp)).differentiableAt (x := z / (3 * (1 + a)))
    exact ((HasDerivAt.comp z hχd.hasDerivAt hlin).mul_const y₀).hasDerivWithinAt
  have hqb : ∀ z ∈ (univ : Set ℝ),
      ‖(deriv χ (z / (3 * (1 + a))) * (1 / (3 * (1 + a)))) * y₀‖ ≤ (2 / 3 : ℝ) := fun z _ ↦ by
    rw [Real.norm_eq_abs, show |deriv χ (z / (3 * (1 + a))) * (1 / (3 * (1 + a))) * y₀| =
        |deriv χ (z / (3 * (1 + a)))| * |y₀| / (3 * (1 + a)) by
      rw [abs_mul, abs_mul, abs_one_div, abs_of_pos hpos]; ring,
      div_le_div_iff₀ hpos (by norm_num)]
    linarith [mul_le_mul (hχ.2.2.2.2.2 (z / (3 * (1 + a)))) hy₀ (abs_nonneg _) zero_le_one]
  intro z₁ z₂ hz
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hqd hqb (mem_univ z₁)
    (mem_univ z₂)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz)] at hlip
  linarith [(abs_le.mp hlip).1]

private lemma surjective_verticalFiber {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ) (y₀ : ℝ) :
    Function.Surjective (fun z : ℝ ↦ z + χ (z / (3 * (1 + a))) * y₀) := fun w ↦ by
  let g : ℝ → ℝ := fun z ↦ z + χ (z / (3 * (1 + a))) * y₀
  have hg_cont : Continuous g :=
    continuous_id.add ((hχ.1.continuous.comp (continuous_id.div_const _)).mul continuous_const)
  have hχ_abs : ∀ z : ℝ, |χ (z / (3 * (1 + a))) * y₀| ≤ |y₀| := fun z ↦ by
    rw [abs_mul, abs_of_nonneg (hχ.2.2.1 _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ.2.2.1 _).2
  let zL : ℝ := w - |y₀| - 1; let zR : ℝ := w + |y₀| + 1
  have hzLR : zL ≤ zR := by dsimp only [zL, zR]; linarith [abs_nonneg y₀]
  have hgL : g zL ≤ w := by dsimp only [g, zL]; linarith [(abs_le.mp (hχ_abs zL)).2]
  have hgR : w ≤ g zR := by dsimp only [g, zR]; linarith [(abs_le.mp (hχ_abs zR)).1]
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hzLR hg_cont.continuousOn ⟨hgL, hgR⟩
  exact ⟨z, hz⟩

/-- Global bijectivity of `flatteningMap χ a f t` on $\mathbb{R}^3$. -/
theorem bijective_flatteningMap {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} (hf : ∀ x', |f t x'| ≤ 2 * (1 + a)) :
    Function.Bijective (flatteningMap χ a f t) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hx0 : x 0 = y 0 := by simpa using congr_arg (fun v : E3 ↦ v 0) hxy
    have hx1 : x 1 = y 1 := by simpa using congr_arg (fun v : E3 ↦ v 1) hxy
    have hproj : tangentialProj x = tangentialProj y := by
      ext i; fin_cases i <;> simp [tangentialProj_def, hx0, hx1]
    have hx2_eq : x 2 + χ (x 2 / (3 * (1 + a))) * f t (tangentialProj x) =
        y 2 + χ (y 2 / (3 * (1 + a))) * f t (tangentialProj x) := by
      simpa [flatteningMap_two, frontExtension_def, hproj] using congr_arg (fun v : E3 ↦ v 2) hxy
    have hx2 := (strictMono_verticalFiber hχ ha (hf (tangentialProj x))).injective hx2_eq
    ext i; fin_cases i <;> assumption
  · obtain ⟨z, hz⟩ := surjective_verticalFiber hχ (a := a) (f t (tangentialProj y)) (y 2)
    refine ⟨vec3 (y 0) (y 1) z, ?_⟩; ext i; fin_cases i
    · simp
    · simp
    · simpa [flatteningMap_two, frontExtension_def, tangentialProj_def] using hz

/-- Exact characterization of points mapped into `movingUpperDomain f t` by `flatteningMap`. -/
theorem flatteningMap_mem_movingUpperDomain_iff {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    (hf : ∀ x', |f t x'| ≤ 2 * (1 + a)) (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningMap χ a f t x ∈ movingUpperDomain f t ↔ x ∈ upperHalfSpace := by
  let g : ℝ → ℝ := fun z ↦ z + χ (z / (3 * (1 + a))) * f t (tangentialProj x)
  have hsm := strictMono_verticalFiber hχ ha (hf (tangentialProj x))
  have h0 : g 0 = f t (tangentialProj x) := by simp [g, hχ.2.2.2.1 0 (by simp)]
  rw [mem_movingUpperDomain, mem_upperHalfSpace, tangentialProj_flatteningMap,
    flatteningMap_two, frontExtension_def]
  change f t (tangentialProj x) < g (x 2) ↔ 0 < x 2; rw [← h0]; exact hsm.lt_iff_lt

/-- Exact characterization of points mapped into `movingLowerDomain f t` by `flatteningMap`. -/
theorem flatteningMap_mem_movingLowerDomain_iff {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    (hf : ∀ x', |f t x'| ≤ 2 * (1 + a)) (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningMap χ a f t x ∈ movingLowerDomain f t ↔ x ∈ lowerHalfSpace := by
  let g : ℝ → ℝ := fun z ↦ z + χ (z / (3 * (1 + a))) * f t (tangentialProj x)
  have hsm := strictMono_verticalFiber hχ ha (hf (tangentialProj x))
  have h0 : g 0 = f t (tangentialProj x) := by simp [g, hχ.2.2.2.1 0 (by simp)]
  rw [mem_movingLowerDomain, mem_lowerHalfSpace, tangentialProj_flatteningMap,
    flatteningMap_two, frontExtension_def]
  change g (x 2) < f t (tangentialProj x) ↔ x 2 < 0; rw [← h0]; exact hsm.lt_iff_lt

/-- Exact characterization of points mapped onto `movingInterface f t` by `flatteningMap`. -/
theorem flatteningMap_mem_movingInterface_iff {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    (hf : ∀ x', |f t x'| ≤ 2 * (1 + a)) (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningMap χ a f t x ∈ movingInterface f t ↔ x ∈ flatInterface := by
  let g : ℝ → ℝ := fun z ↦ z + χ (z / (3 * (1 + a))) * f t (tangentialProj x)
  have hsm := strictMono_verticalFiber hχ ha (hf (tangentialProj x))
  have h0 : g 0 = f t (tangentialProj x) := by simp [g, hχ.2.2.2.1 0 (by simp)]
  rw [mem_movingInterface, mem_flatInterface, tangentialProj_flatteningMap,
    flatteningMap_two, frontExtension_def]
  change g (x 2) = f t (tangentialProj x) ↔ x 2 = 0; rw [← h0]; exact hsm.injective.eq_iff

/-- `flatteningMap` maps `upperHalfSpace` bijectively onto `movingUpperDomain f t`. -/
theorem bijOn_flatteningMap_upperHalfSpace {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    (hf : ∀ x', |f t x'| ≤ 2 * (1 + a)) :
    Set.BijOn (flatteningMap χ a f t) upperHalfSpace (movingUpperDomain f t) :=
  bijOn_of_bijective_iff (bijective_flatteningMap hχ ha hf)
    (flatteningMap_mem_movingUpperDomain_iff hχ ha hf)

/-- `flatteningMap` maps `lowerHalfSpace` bijectively onto `movingLowerDomain f t`. -/
theorem bijOn_flatteningMap_lowerHalfSpace {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    (hf : ∀ x', |f t x'| ≤ 2 * (1 + a)) :
    Set.BijOn (flatteningMap χ a f t) lowerHalfSpace (movingLowerDomain f t) :=
  bijOn_of_bijective_iff (bijective_flatteningMap hχ ha hf)
    (flatteningMap_mem_movingLowerDomain_iff hχ ha hf)

/-- `flatteningMap` maps `flatInterface` bijectively onto `movingInterface f t`. -/
theorem bijOn_flatteningMap_flatInterface {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    (hf : ∀ x', |f t x'| ≤ 2 * (1 + a)) :
    Set.BijOn (flatteningMap χ a f t) flatInterface (movingInterface f t) :=
  bijOn_of_bijective_iff (bijective_flatteningMap hχ ha hf)
    (flatteningMap_mem_movingInterface_iff hχ ha hf)

/-! ### 2. Flattened Differential Operators, Flattened MHD, and Pullback Equivalence -/

/-- Jacobian determinant $J(t, x) = 1 + \partial_3 \psi(t, x)$ of $(x_1, x_2, x_3 + \psi(t, x))$. -/
def flatteningJacobian (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + partialDeriv3 (ψ t) x

/-- Forward Jacobian matrix $[D\Psi(t, x)]$ of $x \mapsto (x_1, x_2, x_3 + \psi(t, x))$. -/
def jacobianMatrix (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0],
    ![partialDeriv 0 (ψ t) x, partialDeriv 1 (ψ t) x, flatteningJacobian ψ t x]]

/-- Inverse Jacobian matrix $A(t, x) = [D\Psi(t, x)]^{-1}$. -/
def invJacobianMatrix (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let J := flatteningJacobian ψ t x
  Matrix.of ![![1, 0, 0], ![0, 1, 0],
    ![-partialDeriv 0 (ψ t) x / J, -partialDeriv 1 (ψ t) x / J, 1 / J]]

lemma flatteningJacobian_def (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : flatteningJacobian ψ t x = 1 + partialDeriv3 (ψ t) x := rfl
@[simp, grind =] lemma flatteningJacobian_apply (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : flatteningJacobian ψ t x = 1 + partialDeriv3 (ψ t) x := rfl
lemma flatteningJacobian_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningJacobian 0 t x = 1 := by simp [flatteningJacobian, partialDeriv_def]

lemma jacobianMatrix_def (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix ψ t x = Matrix.of ![![1, 0, 0], ![0, 1, 0],
      ![partialDeriv 0 (ψ t) x, partialDeriv 1 (ψ t) x, flatteningJacobian ψ t x]] := rfl

/-- Determinant identity $\det[D\Psi] = 1 + \partial_3 \psi$. -/
@[simp] theorem det_jacobianMatrix (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (jacobianMatrix ψ t x).det = flatteningJacobian ψ t x := by
  rw [jacobianMatrix_def, Matrix.det_fin_three]; simp

lemma invJacobianMatrix_def (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    invJacobianMatrix ψ t x = let J := flatteningJacobian ψ t x
      Matrix.of ![![1, 0, 0], ![0, 1, 0],
        ![-partialDeriv 0 (ψ t) x / J, -partialDeriv 1 (ψ t) x / J, 1 / J]] := rfl
@[simp] lemma invJacobianMatrix_zero_front (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    invJacobianMatrix 0 t x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [invJacobianMatrix, partialDeriv_def]

/-- Right-inverse identity $[D\Psi] \cdot A = I_3$ whenever $J(t, x) \ne 0$. -/
theorem jacobianMatrix_mul_invJacobianMatrix {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hJ : flatteningJacobian ψ t x ≠ 0) :
    jacobianMatrix ψ t x * invJacobianMatrix ψ t x = 1 := by
  rw [flatteningJacobian_def, partialDeriv3_def] at hJ; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [jacobianMatrix_def, invJacobianMatrix_def] <;> field_simp [hJ] <;> ring

/-- Left-inverse identity $A \cdot [D\Psi] = I_3$ whenever $J(t, x) \ne 0$. -/
theorem invJacobianMatrix_mul_jacobianMatrix {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hJ : flatteningJacobian ψ t x ≠ 0) :
    invJacobianMatrix ψ t x * jacobianMatrix ψ t x = 1 := by
  rw [flatteningJacobian_def, partialDeriv3_def] at hJ; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [jacobianMatrix_def, invJacobianMatrix_def] <;> field_simp [hJ] <;> ring

private def matrixToCLM (M : Matrix (Fin 3) (Fin 3) ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (M.mulVec w.ofLp)
      map_add' := fun u v ↦ by
        ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext i; simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum] }

private def jacobianCLE (ψ : ℝ → E3 → ℝ) (t : ℝ) (x : E3) (hJ : flatteningJacobian ψ t x ≠ 0) :
    E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse
    (matrixToCLM (jacobianMatrix ψ t x)) (matrixToCLM (invJacobianMatrix ψ t x))
    (fun w ↦ by
      change WithLp.toLp 2 ((invJacobianMatrix ψ t x).mulVec
        ((jacobianMatrix ψ t x).mulVec w.ofLp)) = w
      rw [Matrix.mulVec_mulVec, invJacobianMatrix_mul_jacobianMatrix hJ, Matrix.one_mulVec])
    (fun w ↦ by
      change WithLp.toLp 2 ((jacobianMatrix ψ t x).mulVec
        ((invJacobianMatrix ψ t x).mulVec w.ofLp)) = w
      rw [Matrix.mulVec_mulVec, jacobianMatrix_mul_invJacobianMatrix hJ, Matrix.one_mulVec])

private lemma hasFDerivAt_psiMap {ψ : ℝ → E3 → ℝ} {t : ℝ} {x : E3}
    (hψ : DifferentiableAt ℝ (ψ t) x) :
    HasFDerivAt (fun y : E3 ↦ vec3 (y 0) (y 1) (y 2 + ψ t y))
      (matrixToCLM (jacobianMatrix ψ t x)) x := by
  rw [show (fun y : E3 ↦ vec3 (y 0) (y 1) (y 2 + ψ t y)) =
      fun y ↦ y 0 • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1 +
        (y 2 + ψ t y) • EuclideanSpace.single 2 1 from funext fun y ↦ by
    ext i; fin_cases i <;> simp [vec3_def]]
  have hd0 := (EuclideanSpace.proj (𝕜 := ℝ) (i := (0 : Fin 3))).hasFDerivAt (x := x)
  have hd1 := (EuclideanSpace.proj (𝕜 := ℝ) (i := (1 : Fin 3))).hasFDerivAt (x := x)
  have hd2 := (EuclideanSpace.proj (𝕜 := ℝ) (i := (2 : Fin 3))).hasFDerivAt.add hψ.hasFDerivAt
  refine (((hd0.smul_const _).add (hd1.smul_const _)).add (hd2.smul_const _)).congr_fderiv ?_
  ext w i
  have hw : fderiv ℝ (ψ t) x w = partialDeriv 0 (ψ t) x * w 0 + partialDeriv 1 (ψ t) x * w 1 +
      partialDeriv3 (ψ t) x * w 2 := by
    conv_lhs => rw [vec3_eq_sum' w]
    simp only [map_add, map_smul, smul_eq_mul, partialDeriv3_def, ← partialDeriv_eq_fderiv hψ]; ring
  fin_cases i <;> simp [matrixToCLM, jacobianMatrix_def, dotProduct, Fin.sum_univ_three, hw]; ring

private lemma contDiff_invFun_flatteningMap {χ : ℝ → ℝ} {a : ℝ} {f : ℝ → E2 → ℝ} {t : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hf_smooth : ContDiff ℝ ∞ (f t))
    (hf_bound : ∀ x', |f t x'| ≤ 2 * (1 + a)) :
    ContDiff ℝ ∞ (Equiv.ofBijective (flatteningMap χ a f t)
      (bijective_flatteningMap hχ ha hf_bound)).symm := by
  let e := Equiv.ofBijective (flatteningMap χ a f t) (bijective_flatteningMap hχ ha hf_bound)
  have hΨ_smooth : ContDiff ℝ ∞ (flatteningMap χ a f t) := contDiff_flatteningMap hχ hf_smooth
  have hψ_diff : Differentiable ℝ (frontExtension χ a f t) :=
    (contDiff_frontExtension (a := a) hχ hf_smooth).differentiable (by simp)
  have hJ_ne : ∀ x, flatteningJacobian (frontExtension χ a f) t x ≠ 0 := fun x ↦ by
    rw [flatteningJacobian_def]
    linarith [one_third_le_one_add_partialDeriv3_frontExtension hχ ha hf_bound x]
  rw [contDiff_iff_contDiffAt]; intro y; let x := e.symm y
  have hf_at : ContDiffAt ℝ ∞ (flatteningMap χ a f t) x := hΨ_smooth.contDiffAt
  have hf'_at : HasFDerivAt (flatteningMap χ a f t)
      (jacobianCLE (frontExtension χ a f) t x (hJ_ne x) : E3 →L[ℝ] E3) x :=
    hasFDerivAt_psiMap (hψ_diff x)
  have hloc_eq : (e.symm : E3 → E3) =ᶠ[𝓝 (flatteningMap χ a f t x)]
      hf_at.localInverse hf'_at (by simp) :=
    (hf_at.hasStrictFDerivAt hf'_at (by simp)).localInverse_unique
      (Filter.Eventually.of_forall fun z ↦ e.symm_apply_apply z)
  rw [show y = flatteningMap χ a f t x from (e.apply_symm_apply y).symm]
  exact (hf_at.to_localInverse hf'_at (by simp)).congr_of_eventuallyEq hloc_eq

/-- Global homeomorphism induced by `flatteningMap χ a f t` when $f(t)$ is smooth and satisfies
$|f(t, x')| \le 2(1 + a)$, whose inverse is also globally $C^\infty$. -/
def flatteningHomeomorph (χ : ℝ → ℝ) (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hf_smooth : ContDiff ℝ ∞ (f t))
    (hf_bound : ∀ x', |f t x'| ≤ 2 * (1 + a)) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toEquiv := Equiv.ofBijective (flatteningMap χ a f t) (bijective_flatteningMap hχ ha hf_bound)
  continuous_toFun := by exact (contDiff_flatteningMap hχ hf_smooth).continuous
  continuous_invFun := by exact (contDiff_invFun_flatteningMap hχ ha hf_smooth hf_bound).continuous

@[simp] lemma flatteningHomeomorph_apply {χ : ℝ → ℝ} {a : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (hf_smooth : ContDiff ℝ ∞ (f t)) (hf_bound : ∀ x', |f t x'| ≤ 2 * (1 + a))
    (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningHomeomorph χ a f t hχ ha hf_smooth hf_bound x = flatteningMap χ a f t x := rfl

/-- Smoothness ($C^\infty$) of the global inverse of `flatteningMap χ a f t`. -/
theorem contDiff_flatteningHomeomorph_symm {χ : ℝ → ℝ} {a : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (hf_smooth : ContDiff ℝ ∞ (f t)) (hf_bound : ∀ x', |f t x'| ≤ 2 * (1 + a)) :
    ContDiff ℝ ∞ (flatteningHomeomorph χ a f t hχ ha hf_smooth hf_bound).symm :=
  contDiff_invFun_flatteningMap hχ ha hf_smooth hf_bound

/-- Global $C^\infty$ diffeomorphism theorem for `flatteningMap`: when $\chi$ is an admissible
cutoff, $a \ge 0$, and for every $t \in I$, $f(t) \in C^\infty(\mathbb{R}^2)$ with
$|f(t, x')| \le 2(1 + a)$, then for every $t \in I$ the flattening map $\Psi(t, \cdot)$ has
Jacobian $\ge 1/3$, is a global $C^\infty$ diffeomorphism of $\mathbb{R}^3$, and maps
$\Omega^+$, $\Omega^-$, and $\Gamma$ bijectively onto $\Omega^+(t)$, $\Omega^-(t)$, and
$\Gamma(t)$. -/
theorem flatteningMap_diffeomorphism {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (hf_smooth : ∀ t ∈ I, ContDiff ℝ ∞ (f t))
    (hf_bound : ∀ t ∈ I, ∀ x', |f t x'| ≤ 2 * (1 + a)) :
    ∀ t ∈ I,
      (∀ x, 1 / 3 ≤ 1 + partialDeriv3 (frontExtension χ a f t) x) ∧
      ContDiff ℝ ∞ (flatteningMap χ a f t) ∧
      (∃ ΨInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ ΨInv ∧ Function.LeftInverse ΨInv (flatteningMap χ a f t) ∧
        Function.RightInverse ΨInv (flatteningMap χ a f t)) ∧
      Set.BijOn (flatteningMap χ a f t) upperHalfSpace (movingUpperDomain f t) ∧
      Set.BijOn (flatteningMap χ a f t) lowerHalfSpace (movingLowerDomain f t) ∧
      Set.BijOn (flatteningMap χ a f t) flatInterface (movingInterface f t) := fun t ht ↦
  let H := flatteningHomeomorph χ a f t hχ ha (hf_smooth t ht) (hf_bound t ht)
  ⟨one_third_le_one_add_partialDeriv3_frontExtension hχ ha (hf_bound t ht),
    contDiff_flatteningMap hχ (hf_smooth t ht),
    ⟨H.symm, contDiff_flatteningHomeomorph_symm hχ ha (hf_smooth t ht) (hf_bound t ht),
      fun x ↦ H.symm_apply_apply x, fun y ↦ H.apply_symm_apply y⟩,
    bijOn_flatteningMap_upperHalfSpace hχ ha (hf_bound t ht),
    bijOn_flatteningMap_lowerHalfSpace hχ ha (hf_bound t ht),
    bijOn_flatteningMap_flatInterface hχ ha (hf_bound t ht)⟩

/-- Direct specialization of `flatteningMap_diffeomorphism` under $0 \le a$ and
$\sup_{x'} |f(t, x')| < 1$ for $t \in I$, yielding $\frac{2}{3} \le 1 + \partial_3 \psi$ alongside
global $C^\infty$ diffeomorphism properties. -/
theorem flatteningMap_diffeomorphism_of_lt_one {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (hf_smooth : ∀ t ∈ I, ContDiff ℝ ∞ (f t)) (hf_lt : ∀ t ∈ I, ∀ x', |f t x'| < 1) :
    ∀ t ∈ I,
      (∀ x, 2 / 3 ≤ 1 + partialDeriv3 (frontExtension χ a f t) x) ∧
      (∀ x, 1 / 3 ≤ 1 + partialDeriv3 (frontExtension χ a f t) x) ∧
      ContDiff ℝ ∞ (flatteningMap χ a f t) ∧
      (∃ ΨInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ ΨInv ∧ Function.LeftInverse ΨInv (flatteningMap χ a f t) ∧
        Function.RightInverse ΨInv (flatteningMap χ a f t)) ∧
      Set.BijOn (flatteningMap χ a f t) upperHalfSpace (movingUpperDomain f t) ∧
      Set.BijOn (flatteningMap χ a f t) lowerHalfSpace (movingLowerDomain f t) ∧
      Set.BijOn (flatteningMap χ a f t) flatInterface (movingInterface f t) := fun t ht ↦ by
  have hf1 : ∀ x', |f t x'| ≤ 1 + a := fun x' ↦ by linarith [hf_lt t ht x']
  have hf2 : ∀ s ∈ I, ∀ x', |f s x'| ≤ 2 * (1 + a) := fun s hs x' ↦ by linarith [hf_lt s hs x']
  obtain ⟨h13, hsm, hinv, hU, hL, hI⟩ :=
    flatteningMap_diffeomorphism hχ ha hf_smooth hf2 t ht
  exact ⟨two_thirds_le_one_add_partialDeriv3_frontExtension hχ ha hf1, h13, hsm, hinv, hU, hL, hI⟩

/-- Short-time Lemma 1.1 extension on $[0, T]$: if $|f(0, x')| \le 1$ uniformly and $t \mapsto f(t)$
is continuous at $0$ in $L^\infty(\mathbb{R}^2)$, then there exists $T > 0$ such that
$|f(t, x')| \le 2 \le 2(1 + a)$ and $\Psi(t, \cdot)$ is a global $C^\infty$ diffeomorphism mapping
$\Omega^\pm$ and $\Gamma$ bijectively onto $\Omega^\pm(t)$ and $\Gamma(t)$ for all
$t \in [0, T]$. -/
theorem flatteningMap_diffeomorphism_shortTime {χ : ℝ → ℝ} {a : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (hf_smooth : ∀ t, ContDiff ℝ ∞ (f t)) (hf0 : ∀ x', |f 0 x'| ≤ 1)
    (hf_cont : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t, |t| < δ → ∀ x', |f t x' - f 0 x'| ≤ ε) :
    ∃ T > (0 : ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x', |f t x'| ≤ 2 * (1 + a)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∀ x, 1 / 3 ≤ 1 + partialDeriv3 (frontExtension χ a f t) x) ∧
        ContDiff ℝ ∞ (flatteningMap χ a f t) ∧
        (∃ ΨInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          ContDiff ℝ ∞ ΨInv ∧ Function.LeftInverse ΨInv (flatteningMap χ a f t) ∧
          Function.RightInverse ΨInv (flatteningMap χ a f t)) ∧
        Set.BijOn (flatteningMap χ a f t) upperHalfSpace (movingUpperDomain f t) ∧
        Set.BijOn (flatteningMap χ a f t) lowerHalfSpace (movingLowerDomain f t) ∧
        Set.BijOn (flatteningMap χ a f t) flatInterface (movingInterface f t) := by
  obtain ⟨δ, hδ, hdiff⟩ := hf_cont 1 zero_lt_one
  refine ⟨δ / 2, half_pos hδ, ?_, ?_⟩
  · intro t ht x'
    have htabs : |t| < δ := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
    have h1 : |f t x' - f 0 x'| ≤ 1 := hdiff t htabs x'
    have h2 : |f t x'| ≤ |f t x' - f 0 x'| + |f 0 x'| := by
      simpa [sub_add_cancel] using abs_add_le (f t x' - f 0 x') (f 0 x')
    linarith [hf0 x']
  · refine flatteningMap_diffeomorphism hχ ha (fun t _ ↦ hf_smooth t) ?_
    intro t ht x'
    have htabs : |t| < δ := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
    have h1 : |f t x' - f 0 x'| ≤ 1 := hdiff t htabs x'
    have h2 : |f t x'| ≤ |f t x' - f 0 x'| + |f 0 x'| := by
      simpa [sub_add_cancel] using abs_add_le (f t x' - f 0 x') (f 0 x')
    linarith [hf0 x']

/-- Flattened spatial gradient $\nabla^\psi \varphi(x) = A(t, x)^T \nabla \varphi(x)$. -/
def flattenedGrad (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((invJacobianMatrix ψ t x)ᵀ.mulVec (spatialGrad φ x).ofLp)

/-- Flattened spatial divergence $\nabla^\psi \cdot V(x) = \sum_{i=1}^3 (\nabla^\psi V_i(x))_i$. -/
def flattenedDiv (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, flattenedGrad ψ t (fun y ↦ V y i) x i

/-- Flattened Laplacian $\Delta^\psi \varphi(x) = \nabla^\psi \cdot (\nabla^\psi \varphi)(x)$. -/
def flattenedLaplacian (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  flattenedDiv ψ t (flattenedGrad ψ t φ) x

/-- Modified flattened magnetic field $\breve{B}(t, x) = A(t, x) B(x)$. -/
def modifiedMag (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((invJacobianMatrix ψ t x).mulVec (B x).ofLp)

/-- Modified flattened velocity $\breve{v}(t, x) = A(t, x) v(x) - (0, 0, \partial_t \psi / J)$. -/
def modifiedVel (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((invJacobianMatrix ψ t x).mulVec (v x).ofLp) -
    vec3 0 0 (deriv (fun s ↦ ψ s x) t / flatteningJacobian ψ t x)

/-- Pullback $(\Phi \circ \Psi)(t, x) = \Phi(t, \Psi(t, x))$ along `flatteningMap χ a f`. -/
def flatteningPullback {α : Type*} (χ : ℝ → ℝ) (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → α) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : α :=
  Φ t (flatteningMap χ a f t x)

lemma flattenedGrad_def (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flattenedGrad ψ t φ x =
      WithLp.toLp 2 ((invJacobianMatrix ψ t x)ᵀ.mulVec (spatialGrad φ x).ofLp) := rfl
@[simp, grind =] lemma flattenedGrad_apply (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    flattenedGrad ψ t φ x i = ∑ k : Fin 3, invJacobianMatrix ψ t x k i * spatialGrad φ x k := by
  simp [flattenedGrad_def, Matrix.mulVec, dotProduct]
@[simp] lemma flattenedGrad_zero_front (t : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : flattenedGrad 0 t φ x = spatialGrad φ x := by
  ext i; simp [flattenedGrad_def]
@[simp] lemma flattenedGrad_const (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : flattenedGrad ψ t (fun _ ↦ c) x = 0 := by
  ext i; simp [spatialGrad_def]

lemma flattenedDiv_def (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    flattenedDiv ψ t V x = ∑ i : Fin 3, flattenedGrad ψ t (fun y ↦ V y i) x i := rfl
@[simp, grind =] lemma flattenedDiv_apply (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    flattenedDiv ψ t V x = ∑ i : Fin 3, flattenedGrad ψ t (fun y ↦ V y i) x i := rfl
lemma flattenedDiv_const (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    flattenedDiv ψ t (fun _ ↦ c) x = 0 := by simp

lemma flattenedLaplacian_def (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flattenedLaplacian ψ t φ x = flattenedDiv ψ t (flattenedGrad ψ t φ) x := rfl
@[simp, grind =] lemma flattenedLaplacian_apply (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flattenedLaplacian ψ t φ x = flattenedDiv ψ t (flattenedGrad ψ t φ) x := rfl
lemma flattenedLaplacian_const (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : flattenedLaplacian ψ t (fun _ ↦ c) x = 0 := by simp

lemma modifiedMag_def (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    modifiedMag ψ t B x = WithLp.toLp 2 ((invJacobianMatrix ψ t x).mulVec (B x).ofLp) := rfl
@[simp, grind =] lemma modifiedMag_zero_coord (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    modifiedMag ψ t B x 0 = B x 0 := by
  simp [modifiedMag_def, invJacobianMatrix_def, dotProduct, Fin.sum_univ_three]
@[simp, grind =] lemma modifiedMag_one_coord (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    modifiedMag ψ t B x 1 = B x 1 := by
  simp [modifiedMag_def, invJacobianMatrix_def, dotProduct, Fin.sum_univ_three]
lemma modifiedMag_two_coord (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    modifiedMag ψ t B x 2 = (-partialDeriv 0 (ψ t) x * B x 0 - partialDeriv 1 (ψ t) x * B x 1 +
      B x 2) / flatteningJacobian ψ t x := by
  simp [modifiedMag_def, invJacobianMatrix_def, dotProduct, Fin.sum_univ_three]; ring

lemma modifiedVel_def (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    modifiedVel ψ t v x = WithLp.toLp 2 ((invJacobianMatrix ψ t x).mulVec (v x).ofLp) -
      vec3 0 0 (deriv (fun s ↦ ψ s x) t / flatteningJacobian ψ t x) := rfl
@[simp, grind =] lemma modifiedVel_zero_coord (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    modifiedVel ψ t v x 0 = v x 0 := by
  simp [modifiedVel_def, invJacobianMatrix_def, dotProduct, Fin.sum_univ_three]
@[simp, grind =] lemma modifiedVel_one_coord (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    modifiedVel ψ t v x 1 = v x 1 := by
  simp [modifiedVel_def, invJacobianMatrix_def, dotProduct, Fin.sum_univ_three]
lemma modifiedVel_two_coord (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    modifiedVel ψ t v x 2 = (-partialDeriv 0 (ψ t) x * v x 0 - partialDeriv 1 (ψ t) x * v x 1 +
      v x 2 - deriv (fun s ↦ ψ s x) t) / flatteningJacobian ψ t x := by
  simp [modifiedVel_def, invJacobianMatrix_def, dotProduct, Fin.sum_univ_three]; ring

lemma flatteningPullback_def {α : Type*} (χ : ℝ → ℝ) (a : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → α) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningPullback χ a f Φ t x = Φ t (flatteningMap χ a f t x) := rfl
@[simp, grind =] lemma flatteningPullback_apply {α : Type*} (χ : ℝ → ℝ) (a : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → α) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningPullback χ a f Φ t x = Φ t (flatteningMap χ a f t x) := rfl

/-- Coordinate expansion $\nabla^\psi \cdot V(x) = \sum_{k, i} A_{k i}(t, x) \partial_k V_i(x)$. -/
theorem flattenedDiv_eq_sum_invJacobianMatrix {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hV : DifferentiableAt ℝ V x) :
    flattenedDiv ψ t V x =
      ∑ k : Fin 3, ∑ i : Fin 3, invJacobianMatrix ψ t x k i * partialDeriv k (fun y ↦ V y i) x := by
  rw [flattenedDiv_def]; simp only [flattenedGrad_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialGrad_apply, ← partialDeriv_eq_fderiv (hasFDerivAt_coord3 hV i).differentiableAt]

/-- On the flat interface $\Gamma$, the flattening Jacobian of `frontExtension` equals $1$. -/
theorem flatteningJacobian_frontExtension_flatInterface {χ : ℝ → ℝ} {a : ℝ}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatInterface) :
    flatteningJacobian (frontExtension χ a f) t x = 1 := by
  rw [flatteningJacobian_def, partialDeriv3_frontExtension_of_mem_flatInterface hχ ha f t hx,
    add_zero]

/-- On the flat interface $\Gamma$, $\breve{B}_3 = \langle B(x), n(t, x') \rangle$. -/
theorem modifiedMag_two_flatInterface {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatInterface) :
    modifiedMag (frontExtension χ a f) t B x 2 = ⟪B x, frontNormal f t (tangentialProj x)⟫_ℝ := by
  have hle : |x 2| ≤ 3 * (1 + a) := by rw [mem_flatInterface.mp hx, abs_zero]; linarith
  rw [modifiedMag_two_coord, flatteningJacobian_frontExtension_flatInterface hχ ha f t hx,
    partialDeriv_zero_frontExtension_of_abs_le hχ ha f t hle,
    partialDeriv_one_frontExtension_of_abs_le hχ ha f t hle, inner_eq_coord_sum', frontNormal_def]
  simp; ring

/-- Vanishing of $\breve{B}_3$ on $\Gamma$ under $B \cdot n = 0$. -/
theorem modifiedMag_two_flatInterface_eq_zero {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ flatInterface) (hBn : ⟪B x, frontNormal f t (tangentialProj x)⟫_ℝ = 0) :
    modifiedMag (frontExtension χ a f) t B x 2 = 0 := by
  rw [modifiedMag_two_flatInterface hχ ha f t B hx, hBn]

/-- On $\Gamma$, $\breve{v}_3 = \langle v(x), n(t, x') \rangle - \partial_t f(t, x')$. -/
theorem modifiedVel_two_flatInterface {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatInterface) :
    modifiedVel (frontExtension χ a f) t v x 2 =
      ⟪v x, frontNormal f t (tangentialProj x)⟫_ℝ - deriv (fun s ↦ f s (tangentialProj x)) t := by
  have hdt : deriv (fun s ↦ frontExtension χ a f s x) t =
      deriv (fun s ↦ f s (tangentialProj x)) t := by
    congr 1; ext s; exact frontExtension_of_mem_flatInterface hχ ha f s hx
  rw [show modifiedVel (frontExtension χ a f) t v x = modifiedMag (frontExtension χ a f) t v x -
      vec3 0 0 (deriv (fun s ↦ frontExtension χ a f s x) t /
        flatteningJacobian (frontExtension χ a f) t x) from rfl,
    PiLp.sub_apply, modifiedMag_two_flatInterface hχ ha f t v hx, hdt,
    flatteningJacobian_frontExtension_flatInterface hχ ha f t hx, vec3_two, div_one]

/-- Vanishing of $\breve{v}_3$ on $\Gamma$ under $\partial_t f = v \cdot n$. -/
theorem modifiedVel_two_flatInterface_eq_zero {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    (ha : 0 ≤ a) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ flatInterface)
    (hkin : deriv (fun s ↦ f s (tangentialProj x)) t =
      ⟪v x, frontNormal f t (tangentialProj x)⟫_ℝ) :
    modifiedVel (frontExtension χ a f) t v x 2 = 0 := by
  rw [modifiedVel_two_flatInterface hχ ha f t v hx, hkin, sub_self]

/-- Flattened compressible inviscid MHD system in log-density variables $(h, v, B)$ on a fixed
domain $I \times U \subseteq \mathbb{R} \times \mathbb{R}^3$. -/
def IsFlattenedMHDSolutionOn (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U,
    deriv (fun s ↦ h s x) t + directionalDeriv (modifiedVel ψ t (v t) x) (h t) x +
      flattenedDiv ψ t (v t) x = 0 ∧
    deriv (fun s ↦ v s x) t + directionalDeriv (modifiedVel ψ t (v t) x) (v t) x +
      logSoundSpeedSq γGas (h t x) • flattenedGrad ψ t (h t) x +
      (Real.exp (h t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x =
        (Real.exp (h t x))⁻¹ • directionalDeriv (modifiedMag ψ t (B t) x) (B t) x ∧
    deriv (fun s ↦ B s x) t + directionalDeriv (modifiedVel ψ t (v t) x) (B t) x +
      flattenedDiv ψ t (v t) x • B t x = directionalDeriv (modifiedMag ψ t (B t) x) (v t) x ∧
    flattenedDiv ψ t (B t) x = 0

lemma isFlattenedMHDSolutionOn_def (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsFlattenedMHDSolutionOn γGas ψ I U h v B ↔ ∀ t ∈ I, ∀ x ∈ U,
      deriv (fun s ↦ h s x) t + directionalDeriv (modifiedVel ψ t (v t) x) (h t) x +
        flattenedDiv ψ t (v t) x = 0 ∧
      deriv (fun s ↦ v s x) t + directionalDeriv (modifiedVel ψ t (v t) x) (v t) x +
        logSoundSpeedSq γGas (h t x) • flattenedGrad ψ t (h t) x +
        (Real.exp (h t x))⁻¹ • flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x =
          (Real.exp (h t x))⁻¹ • directionalDeriv (modifiedMag ψ t (B t) x) (B t) x ∧
      deriv (fun s ↦ B s x) t + directionalDeriv (modifiedVel ψ t (v t) x) (B t) x +
        flattenedDiv ψ t (v t) x • B t x = directionalDeriv (modifiedMag ψ t (B t) x) (v t) x ∧
      flattenedDiv ψ t (B t) x = 0 := Iff.rfl

/-- Flattened Kelvin–Helmholtz tangential-discontinuity boundary conditions on $\Gamma$. -/
def SatisfiesFlattenedKHBoundary (γGas : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ flatInterface, let x' := tangentialProj x; let n := frontNormal f t x'
    deriv (fun s ↦ f s x') t = ⟪vPos t x, n⟫_ℝ ∧
    interfaceJump (Real.exp (hPos t x * γGas) + ‖BPos t x‖ ^ 2 / 2)
      (Real.exp (hNeg t x * γGas) + ‖BNeg t x‖ ^ 2 / 2) = 0 ∧
    interfaceJump ⟪vPos t x, n⟫_ℝ ⟪vNeg t x, n⟫_ℝ = 0 ∧
    ⟪BPos t x, n⟫_ℝ = 0 ∧ ⟪BNeg t x, n⟫_ℝ = 0

lemma satisfiesFlattenedKHBoundary_def (γGas : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesFlattenedKHBoundary γGas f t hPos hNeg vPos vNeg BPos BNeg ↔
      ∀ x ∈ flatInterface, let x' := tangentialProj x; let n := frontNormal f t x'
        deriv (fun s ↦ f s x') t = ⟪vPos t x, n⟫_ℝ ∧
        interfaceJump (Real.exp (hPos t x * γGas) + ‖BPos t x‖ ^ 2 / 2)
          (Real.exp (hNeg t x * γGas) + ‖BNeg t x‖ ^ 2 / 2) = 0 ∧
        interfaceJump ⟪vPos t x, n⟫_ℝ ⟪vNeg t x, n⟫_ℝ = 0 ∧
        ⟪BPos t x, n⟫_ℝ = 0 ∧ ⟪BNeg t x, n⟫_ℝ = 0 := Iff.rfl

private lemma flattenedGrad_pullback {ψ : ℝ → E3 → ℝ} {t : ℝ} {x : E3} {φ : E3 → ℝ}
    (hψ : DifferentiableAt ℝ (ψ t) x) (hJ : flatteningJacobian ψ t x ≠ 0)
    (hφ : DifferentiableAt ℝ φ (vec3 (x 0) (x 1) (x 2 + ψ t x))) :
    flattenedGrad ψ t (fun y ↦ φ (vec3 (y 0) (y 1) (y 2 + ψ t y))) x =
      spatialGrad φ (vec3 (x 0) (x 1) (x 2 + ψ t x)) := by
  set z := vec3 (x 0) (x 1) (x 2 + ψ t x)
  have hcomp : HasFDerivAt (fun y ↦ φ (vec3 (y 0) (y 1) (y 2 + ψ t y)))
      ((fderiv ℝ φ z).comp (matrixToCLM (jacobianMatrix ψ t x))) x :=
    hφ.hasFDerivAt.comp x (hasFDerivAt_psiMap hψ)
  have hgrad_comp : ∀ k : Fin 3,
      spatialGrad (fun y ↦ φ (vec3 (y 0) (y 1) (y 2 + ψ t y))) x k =
        ∑ m : Fin 3, jacobianMatrix ψ t x m k * spatialGrad φ z m := fun k ↦ by
    rw [spatialGrad_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hm : matrixToCLM (jacobianMatrix ψ t x) (EuclideanSpace.single k 1) =
        jacobianMatrix ψ t x 0 k • EuclideanSpace.single 0 1 +
        jacobianMatrix ψ t x 1 k • EuclideanSpace.single 1 1 +
        jacobianMatrix ψ t x 2 k • EuclideanSpace.single 2 1 := by
      ext m; fin_cases m <;> fin_cases k <;> simp [matrixToCLM]
    rw [hm, Fin.sum_univ_three]; simp [map_add, map_smul, spatialGrad_apply]
  ext i
  have h1 : flattenedGrad ψ t (fun y ↦ φ (vec3 (y 0) (y 1) (y 2 + ψ t y))) x i =
      ∑ m : Fin 3, (∑ k : Fin 3, jacobianMatrix ψ t x m k * invJacobianMatrix ψ t x k i) *
        spatialGrad φ z m := by
    rw [flattenedGrad_apply]; simp_rw [hgrad_comp, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1]
  have hentry : ∀ m : Fin 3,
      (∑ k : Fin 3, jacobianMatrix ψ t x m k * invJacobianMatrix ψ t x k i) =
        (if m = i then (1 : ℝ) else 0) := fun m ↦ by
    rw [← Matrix.mul_apply, jacobianMatrix_mul_invJacobianMatrix hJ, Matrix.one_apply]
  simp [hentry]

private lemma flattenedDiv_pullback {ψ : ℝ → E3 → ℝ} {t : ℝ} {x : E3} {U : E3 → E3}
    (hψ : DifferentiableAt ℝ (ψ t) x) (hJ : flatteningJacobian ψ t x ≠ 0)
    (hU : DifferentiableAt ℝ U (vec3 (x 0) (x 1) (x 2 + ψ t x))) :
    flattenedDiv ψ t (fun y ↦ U (vec3 (y 0) (y 1) (y 2 + ψ t y))) x =
      spatialDiv U (vec3 (x 0) (x 1) (x 2 + ψ t x)) := by
  rw [flattenedDiv_def, spatialDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [flattenedGrad_pullback hψ hJ (hasFDerivAt_coord3 hU i).differentiableAt,
    spatialGrad_apply, fderiv_coord3_apply hU i]

private lemma directionalDeriv_modifiedMag_pullback {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : ℝ → E3 → ℝ} {t : ℝ} {x : E3} {W : E3 → E3}
    {Φ : E3 → G} (hψ : DifferentiableAt ℝ (ψ t) x) (hJ : flatteningJacobian ψ t x ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ (vec3 (x 0) (x 1) (x 2 + ψ t x))) :
    directionalDeriv (modifiedMag ψ t (fun y ↦ W (vec3 (y 0) (y 1) (y 2 + ψ t y))) x)
        (fun y ↦ Φ (vec3 (y 0) (y 1) (y 2 + ψ t y))) x =
      directionalDeriv (W (vec3 (x 0) (x 1) (x 2 + ψ t x))) Φ
        (vec3 (x 0) (x 1) (x 2 + ψ t x)) := by
  set z := vec3 (x 0) (x 1) (x 2 + ψ t x)
  have hcomp : HasFDerivAt (fun y ↦ Φ (vec3 (y 0) (y 1) (y 2 + ψ t y)))
      ((fderiv ℝ Φ z).comp (matrixToCLM (jacobianMatrix ψ t x))) x :=
    hΦ.hasFDerivAt.comp x (hasFDerivAt_psiMap hψ)
  rw [directionalDeriv_def, directionalDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hJA : matrixToCLM (jacobianMatrix ψ t x)
      (modifiedMag ψ t (fun y ↦ W (vec3 (y 0) (y 1) (y 2 + ψ t y))) x) = W z := by
    change WithLp.toLp 2 ((jacobianMatrix ψ t x).mulVec
      ((invJacobianMatrix ψ t x).mulVec (W z).ofLp)) = W z
    rw [Matrix.mulVec_mulVec, jacobianMatrix_mul_invJacobianMatrix hJ, Matrix.one_mulVec]
  rw [hJA]

private lemma convective_pullback {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : ℝ → E3 → ℝ} {t : ℝ} {x : E3} {u : ℝ → E3 → E3} {Φ : ℝ → E3 → G}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) (hJ : flatteningJacobian ψ t x ≠ 0)
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, vec3 (x 0) (x 1) (x 2 + ψ t x))) :
    deriv (fun s ↦ Φ s (vec3 (x 0) (x 1) (x 2 + ψ s x))) t +
        directionalDeriv (modifiedVel ψ t (fun y ↦ u t (vec3 (y 0) (y 1) (y 2 + ψ t y))) x)
          (fun y ↦ Φ t (vec3 (y 0) (y 1) (y 2 + ψ t y))) x =
      deriv (fun s ↦ Φ s (vec3 (x 0) (x 1) (x 2 + ψ t x))) t +
        directionalDeriv (u t (vec3 (x 0) (x 1) (x 2 + ψ t x))) (Φ t)
          (vec3 (x 0) (x 1) (x 2 + ψ t x)) := by
  set z := vec3 (x 0) (x 1) (x 2 + ψ t x)
  have hψt := (hasDerivAt_time_of_uncurry hψ).differentiableAt.hasDerivAt
  have hΨt : HasDerivAt (fun s : ℝ ↦ vec3 (x 0) (x 1) (x 2 + ψ s x))
      (vec3 0 0 (deriv (fun s ↦ ψ s x) t)) t := by
    rw [show (fun s : ℝ ↦ vec3 (x 0) (x 1) (x 2 + ψ s x)) =
        fun s ↦ x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
          (x 2 + ψ s x) • EuclideanSpace.single 2 1 from funext fun s ↦ by
      ext i; fin_cases i <;> simp [vec3_def]]
    refine (((hasDerivAt_const t _).add (hasDerivAt_const t _)).add
      ((hψt.const_add (x 2)).smul_const _)).congr_deriv ?_
    ext i; fin_cases i <;> simp [vec3_def]
  have hdt := deriv_comp_spacetime (γ := fun s ↦ vec3 (x 0) (x 1) (x 2 + ψ s x)) hΦ hΨt
  have hcomp : HasFDerivAt (fun y ↦ Φ t (vec3 (y 0) (y 1) (y 2 + ψ t y)))
      ((fderiv ℝ (Φ t) z).comp (matrixToCLM (jacobianMatrix ψ t x))) x :=
    (hasFDerivAt_space_of_uncurry hΦ).differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_psiMap (hasFDerivAt_space_of_uncurry hψ).differentiableAt)
  have hJv : matrixToCLM (jacobianMatrix ψ t x)
      (modifiedVel ψ t (fun y ↦ u t (vec3 (y 0) (y 1) (y 2 + ψ t y))) x) =
        u t z - vec3 0 0 (deriv (fun s ↦ ψ s x) t) := by
    rw [modifiedVel_def, map_sub]
    have hJA : matrixToCLM (jacobianMatrix ψ t x)
        (WithLp.toLp 2 ((invJacobianMatrix ψ t x).mulVec (u t z).ofLp)) = u t z := by
      change WithLp.toLp 2 ((jacobianMatrix ψ t x).mulVec
        ((invJacobianMatrix ψ t x).mulVec (u t z).ofLp)) = u t z
      rw [Matrix.mulVec_mulVec, jacobianMatrix_mul_invJacobianMatrix hJ, Matrix.one_mulVec]
    have hJ' : 1 + partialDeriv 2 (ψ t) x ≠ 0 := by
      rwa [flatteningJacobian_def, partialDeriv3_def] at hJ
    have hJ3 : matrixToCLM (jacobianMatrix ψ t x)
        (vec3 0 0 (deriv (fun s ↦ ψ s x) t / flatteningJacobian ψ t x)) =
          vec3 0 0 (deriv (fun s ↦ ψ s x) t) := by
      ext i; fin_cases i
      · simp [matrixToCLM, jacobianMatrix_def, dotProduct, Fin.sum_univ_three]
      · simp [matrixToCLM, jacobianMatrix_def, dotProduct, Fin.sum_univ_three]
      · simp [matrixToCLM, jacobianMatrix_def, dotProduct, Fin.sum_univ_three,
          mul_div_cancel₀ _ hJ']
    rw [hJA, hJ3]
  rw [hdt, directionalDeriv_def, directionalDeriv_def, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, hJv, map_sub]; abel

private lemma diffAt_uncurry_frontExtension {χ : ℝ → ℝ} {a : ℝ} (hχ : IsAdmissibleCutoff χ)
    {f : ℝ → E2 → ℝ} {t : ℝ} {x : E3}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, tangentialProj x)) :
    DifferentiableAt ℝ (Function.uncurry (frontExtension χ a f)) (t, x) := by
  have hp2' : DifferentiableAt ℝ (fun p : ℝ × E3 ↦ p.2 2 / (3 * (1 + a))) (t, x) :=
    ((((contDiff_piLp_apply 2 (i := 2)).comp contDiff_snd).div_const (3 * (1 + a))).differentiable
      (n := 1) one_ne_zero) (t, x)
  have hcut : DifferentiableAt ℝ (fun p : ℝ × E3 ↦ χ (p.2 2 / (3 * (1 + a)))) (t, x) :=
    ((hχ.1.differentiable (by simp)).differentiableAt).comp (t, x) hp2'
  have hproj : DifferentiableAt ℝ (fun p : ℝ × E3 ↦ (p.1, tangentialProj p.2)) (t, x) :=
    differentiableAt_fst.prodMk
      ((contDiff_tangentialProj (n := 1).differentiable one_ne_zero _).comp (t, x)
        differentiableAt_snd)
  have hfp : DifferentiableAt ℝ
      ((Function.uncurry f) ∘ fun p : ℝ × E3 ↦ (p.1, tangentialProj p.2)) (t, x) :=
    hf.comp (t, x) hproj
  exact hcut.mul hfp

/-- Pointwise pullback equivalence between `IsFlattenedMHDSolutionOn` on $I \times U$ and
`IsLogDensityMHDSolutionOn` on the moving domain $\Psi(t, U)$. -/
theorem isFlattenedMHDSolutionOn_pullback_iff {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))} {V : ℝ → Set (EuclideanSpace ℝ (Fin 3))}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hf_bound : ∀ t ∈ I, ∀ x', |f t x'| ≤ 2 * (1 + a))
    (hf_diff : ∀ t ∈ I, ∀ x', DifferentiableAt ℝ (Function.uncurry f) (t, x'))
    (hBij : ∀ t ∈ I, Set.BijOn (flatteningMap χ a f t) U (V t))
    (hσ : ∀ t ∈ I, ∀ z ∈ V t, DifferentiableAt ℝ (Function.uncurry σ) (t, z))
    (hu : ∀ t ∈ I, ∀ z ∈ V t, DifferentiableAt ℝ (Function.uncurry u) (t, z))
    (hH : ∀ t ∈ I, ∀ z ∈ V t, DifferentiableAt ℝ (Function.uncurry H) (t, z)) :
    IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I U
        (flatteningPullback χ a f σ) (flatteningPullback χ a f u) (flatteningPullback χ a f H) ↔
      ∀ t ∈ I, ∀ z ∈ V t,
        deriv (fun s ↦ σ s z) t + directionalDeriv (u t z) (σ t) z + spatialDiv (u t) z = 0 ∧
        deriv (fun s ↦ u s z) t + directionalDeriv (u t z) (u t) z -
          (Real.exp (σ t z))⁻¹ • directionalDeriv (H t z) (H t) z +
          logSoundSpeedSq γGas (σ t z) • spatialGrad (σ t) z +
          (Real.exp (σ t z))⁻¹ • spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) z = 0 ∧
        deriv (fun s ↦ H s z) t + directionalDeriv (u t z) (H t) z +
          spatialDiv (u t) z • H t z - directionalDeriv (H t z) (u t) z = 0 ∧
        spatialDiv (H t) z = 0 := by
  rw [isFlattenedMHDSolutionOn_def]; refine forall₂_congr fun t ht ↦ ?_
  rw [(hBij t ht).forall]; refine forall₂_congr fun x hx ↦ ?_
  let ψ := frontExtension χ a f; let z := vec3 (x 0) (x 1) (x 2 + ψ t x)
  have hz : z ∈ V t := (hBij t ht).mapsTo hx
  have hψ_st : DifferentiableAt ℝ (Function.uncurry ψ) (t, x) :=
    diffAt_uncurry_frontExtension hχ (hf_diff t ht (tangentialProj x))
  have hψx := (hasFDerivAt_space_of_uncurry hψ_st).differentiableAt
  have hJ : flatteningJacobian ψ t x ≠ 0 := by
    rw [flatteningJacobian_def]
    linarith [one_third_le_one_add_partialDeriv3_frontExtension hχ ha (hf_bound t ht) x]
  have hσz := (hasFDerivAt_space_of_uncurry (hσ t ht z hz)).differentiableAt
  have huz := (hasFDerivAt_space_of_uncurry (hu t ht z hz)).differentiableAt
  have hHz := (hasFDerivAt_space_of_uncurry (hH t ht z hz)).differentiableAt
  have hnormH : DifferentiableAt ℝ (fun y ↦ ‖H t y‖ ^ 2 / 2) z := by
    have hsq : (fun y ↦ ‖H t y‖ ^ 2 / 2) = fun y ↦ (2 : ℝ)⁻¹ * ⟪H t y, H t y⟫_ℝ := by
      ext y; rw [real_inner_self_eq_norm_sq]; ring
    rw [hsq]; exact (differentiableAt_const _).mul (hHz.inner ℝ hHz)
  unfold flatteningPullback flatteningMap
  change (deriv (fun s ↦ σ s (vec3 (x 0) (x 1) (x 2 + ψ s x))) t + _ + _ = 0 ∧ _) ↔ _
  rw [convective_pullback (u := u) hψ_st hJ (hσ t ht z hz),
    convective_pullback (u := u) hψ_st hJ (hu t ht z hz),
    convective_pullback (u := u) hψ_st hJ (hH t ht z hz),
    flattenedDiv_pullback hψx hJ huz, flattenedDiv_pullback hψx hJ hHz,
    flattenedGrad_pullback hψx hJ hσz, flattenedGrad_pullback hψx hJ hnormH,
    directionalDeriv_modifiedMag_pullback (W := H t) hψx hJ hHz,
    directionalDeriv_modifiedMag_pullback (W := H t) hψx hJ huz]
  refine and_congr_right' (and_congr ?_ (and_congr sub_eq_zero.symm Iff.rfl))
  constructor <;> intro hm <;> ext i <;>
    have hi := congr_arg (fun w : E3 ↦ w i) hm <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hi ⊢ <;> linarith

/-- Equivalence of `SatisfiesLogKHBoundary` on $\Gamma(t)$ and `SatisfiesFlattenedKHBoundary` on
$\Gamma$ under `flatteningPullback`. -/
theorem satisfiesFlattenedKHBoundary_pullback_iff {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a)
    (hf_bound : ∀ x', |f t x'| ≤ 2 * (1 + a))
    (σPos σNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesFlattenedKHBoundary γGas f t
        (flatteningPullback χ a f σPos) (flatteningPullback χ a f σNeg)
        (flatteningPullback χ a f uPos) (flatteningPullback χ a f uNeg)
        (flatteningPullback χ a f HPos) (flatteningPullback χ a f HNeg) ↔
      SatisfiesLogKHBoundary γGas f t σPos σNeg uPos uNeg HPos HNeg := by
  rw [satisfiesFlattenedKHBoundary_def, satisfiesLogKHBoundary_def,
    (bijOn_flatteningMap_flatInterface hχ ha hf_bound).forall]
  refine forall₂_congr fun x _hx ↦ ?_
  simp only [flatteningPullback_apply, tangentialProj_flatteningMap, interfaceJump_def,
    sub_eq_zero]; tauto

/-- Full free-boundary-to-fixed-domain pullback theorem: any differentiable solution
$(\sigma^\pm, u^\pm, H^\pm)$ of the log-density MHD system on $\Omega^\pm(t)$ satisfying
`SatisfiesLogKHBoundary` on $\Gamma(t)$ pulls back via `flatteningPullback` to a solution of
`IsFlattenedMHDSolutionOn` on $\Omega^\pm$ satisfying `SatisfiesFlattenedKHBoundary` on $\Gamma$. -/
theorem flattenedMHD_of_logDensityMHD {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {σPos σNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hf_bound : ∀ t ∈ I, ∀ x', |f t x'| ≤ 2 * (1 + a))
    (hf_diff : ∀ t ∈ I, ∀ x', DifferentiableAt ℝ (Function.uncurry f) (t, x'))
    (hσPos : ∀ t ∈ I, ∀ z ∈ movingUpperDomain f t,
      DifferentiableAt ℝ (Function.uncurry σPos) (t, z))
    (huPos : ∀ t ∈ I, ∀ z ∈ movingUpperDomain f t,
      DifferentiableAt ℝ (Function.uncurry uPos) (t, z))
    (hHPos : ∀ t ∈ I, ∀ z ∈ movingUpperDomain f t,
      DifferentiableAt ℝ (Function.uncurry HPos) (t, z))
    (hσNeg : ∀ t ∈ I, ∀ z ∈ movingLowerDomain f t,
      DifferentiableAt ℝ (Function.uncurry σNeg) (t, z))
    (huNeg : ∀ t ∈ I, ∀ z ∈ movingLowerDomain f t,
      DifferentiableAt ℝ (Function.uncurry uNeg) (t, z))
    (hHNeg : ∀ t ∈ I, ∀ z ∈ movingLowerDomain f t,
      DifferentiableAt ℝ (Function.uncurry HNeg) (t, z))
    (hUpper : ∀ t ∈ I, IsLogDensityMHDSolutionOn γGas {t} (movingUpperDomain f t) σPos uPos HPos)
    (hLower : ∀ t ∈ I, IsLogDensityMHDSolutionOn γGas {t} (movingLowerDomain f t) σNeg uNeg HNeg)
    (hKH : ∀ t ∈ I, SatisfiesLogKHBoundary γGas f t σPos σNeg uPos uNeg HPos HNeg) :
    IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I upperHalfSpace
      (flatteningPullback χ a f σPos) (flatteningPullback χ a f uPos)
      (flatteningPullback χ a f HPos) ∧
    IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I lowerHalfSpace
      (flatteningPullback χ a f σNeg) (flatteningPullback χ a f uNeg)
      (flatteningPullback χ a f HNeg) ∧
    ∀ t ∈ I, SatisfiesFlattenedKHBoundary γGas f t
      (flatteningPullback χ a f σPos) (flatteningPullback χ a f σNeg)
      (flatteningPullback χ a f uPos) (flatteningPullback χ a f uNeg)
      (flatteningPullback χ a f HPos) (flatteningPullback χ a f HNeg) :=
  ⟨(isFlattenedMHDSolutionOn_pullback_iff hχ ha hf_bound hf_diff
      (fun t ht ↦ bijOn_flatteningMap_upperHalfSpace hχ ha (hf_bound t ht))
      hσPos huPos hHPos).mpr fun t ht z hz ↦ hUpper t ht t rfl z hz,
   (isFlattenedMHDSolutionOn_pullback_iff hχ ha hf_bound hf_diff
      (fun t ht ↦ bijOn_flatteningMap_lowerHalfSpace hχ ha (hf_bound t ht))
      hσNeg huNeg hHNeg).mpr fun t ht z hz ↦ hLower t ht t rfl z hz,
   fun t ht ↦ (satisfiesFlattenedKHBoundary_pullback_iff hχ ha (hf_bound t ht)
      σPos σNeg uPos uNeg HPos HNeg).mpr (hKH t ht)⟩

end Papers.arxiv_2504_18303
