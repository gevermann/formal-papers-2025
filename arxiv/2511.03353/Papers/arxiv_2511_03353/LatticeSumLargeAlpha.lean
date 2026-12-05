module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2511_03353.PsiNumeric

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Gaussian Fourier Transforms, Poisson Summation, and Large-`α` Coercivity of `Ψ_{α,v}`

This module establishes the 2D Gaussian and Gaussian-Hessian Fourier transforms, Poisson summation
identities on `hexSubmodule` (`A₂`) and `dualHexSubmodule` (`Â₂`), the lattice-sum functions
`psiSum` (`Ψ_{α,v}`) and `psiDualSum` together with their periodicity and rotation equivalence, the
exact evaluation and sharp lower bound for the first-dual-shell cosine sum over `hexVoronoiCell`
(Claim C.1), and the large-`α` coercivity estimate of Lemma C.1 (`210large`).

## Main declarations

- **Gaussian Hessian and `Ψ_{α,v}` definitions**: `hessGaussianEntry`, `hessGaussianEntry_def`,
  `hessGaussianEntry_comm`, `hessGaussianEntry_neg`, `sum_hessGaussianEntry_mul`, `psiSum`,
  `psiSum_def`, `psiSum_nonneg`, `psiSum_periodic`, `psiDualSum`, `psiDualSum_def`,
  `psiDualSum_nonneg`, `psiDualSum_periodic`, `psiDualSum_eq_psiSum`.
- **2D Fourier transforms and Poisson summation**: `fourier_gaussianFn`,
  `fourier_hessGaussianEntry`, `summable_hessGaussianEntry`, `summable_hessGaussianEntry_cos`,
  `summable_dual_gaussianFn_mul_coord`, `tsum_hessGaussianEntry_cos`, `summable_psiSum_term`,
  `summable_psiDualSum_term`, `fourier_inner_sq_gaussianFn_inv`, `summable_psiSum_poisson_term`,
  `summable_psiSum_sub_zero_poisson_term`, `psiSum_eq_poisson`, `psiSum_sub_zero_eq_poisson`.
- **Claim C.1 (`wsufirstshell`)**: `sum_firstDualShell_shellCosWeight_hexVoronoiVertex`,
  `wsufirstshell_counterexample`, `sum_firstDualShell_shellCosWeight_ge`.
- **Lemma C.1 (`210large`)**: `sum_regularHexagon_poisson_term_ge`,
  `psiSum_sub_zero_ge_firstDualShell`, `psiSum_sub_zero_ge_large_alpha`,
  `psiDualSum_sub_zero_ge_large_alpha`.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`):
- `sec:conventionFourier`, `eq:hPa`: `fourier_gaussianFn`.
- Section 3.2 Step 3 (`nabla2pab`, Poisson summation for `∂²_{ab} G_α`): `hessGaussianEntry`,
  `fourier_hessGaussianEntry`, `tsum_hessGaussianEntry_cos`.
- Section 2.5 (`def:Psia`, Remark after `prop:minimality`): `psiSum`, `psiDualSum`,
  `psiSum_periodic`, `psiDualSum_eq_psiSum`.
- Appendix C.1 (`PoissonPsia`, `prepialphahal`, `pialphahal`, `wsufirstshell`, `210large`):
  `psiSum_eq_poisson`, `psiSum_sub_zero_eq_poisson`, `sum_regularHexagon_poisson_term_ge`,
  `sum_firstDualShell_shellCosWeight_ge`, `psiSum_sub_zero_ge_firstDualShell`,
  `psiSum_sub_zero_ge_large_alpha`.

## Formalization notes

In Claim C.1 (`wsufirstshell`, `arXiv:2511.03353v1`), the stated constant `48` does not hold across
all `u ∈ ℋ`: at `hexVoronoiVertex`, `|⟪u, s⟫_ℝ| = 2 / 3 > 1 / 2` for two vertices of
`firstDualShell`, yielding `∑ s ∈ firstDualShell, shellCosWeight s hexVoronoiVertex = 18 < 64 / 3 =
48 * rStar ^ 2 * ‖hexVoronoiVertex‖ ^ 2` (`wsufirstshell_counterexample`). The sharp lower bound
over `hexVoronoiCell` has constant `81 / 2` (`sum_firstDualShell_shellCosWeight_ge`), attained at
`hexVoronoiVertex`, which gives `(81 / 16)` in place of `6` in `psiSum_sub_zero_ge_firstDualShell`
and leaves Lemma C.1 (`210large`) unchanged.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Complex
open scoped InnerProductSpace FourierTransform SchwartzMap LineDeriv

/-! ### Gaussian Hessian entries and `Ψ_{α,v}` lattice sums -/

section BasicDefs

/-- Entry `(a, b)` of the Hessian matrix `∂²_{ab} G_α(x)` of the planar Gaussian
`G_α(x) = exp (-π α ‖x‖²)`. -/
noncomputable def hessGaussianEntry (α : ℝ) (a b : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.pi * α * (2 * Real.pi * α * x a * x b - (if a = b then 1 else 0)) * gaussianFn α x

theorem hessGaussianEntry_def (α : ℝ) (a b : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hessGaussianEntry α a b x =
      2 * Real.pi * α * (2 * Real.pi * α * x a * x b - (if a = b then 1 else 0)) *
        gaussianFn α x := by rfl

/-- Symmetry `∂²_{ab} G_α(x) = ∂²_{ba} G_α(x)`. -/
theorem hessGaussianEntry_comm (α : ℝ) (a b : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hessGaussianEntry α a b x = hessGaussianEntry α b a x := by
  simp only [hessGaussianEntry_def, eq_comm (a := a) (b := b)]; ring

/-- Evenness `∂²_{ab} G_α(-x) = ∂²_{ab} G_α(x)`. -/
@[simp]
theorem hessGaussianEntry_neg (α : ℝ) (a b : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hessGaussianEntry α a b (-x) = hessGaussianEntry α a b x := by
  simp only [hessGaussianEntry_def, gaussianFn_def, PiLp.neg_apply, norm_neg]; ring

/-- Quadratic form of the Gaussian Hessian:
`∑_{a,b} ∂²_{ab} G_α(x) u_a u_b = 2π α (2π α ⟪x, u⟫² - ‖u‖²) G_α(x)`. -/
theorem sum_hessGaussianEntry_mul (α : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    ∑ a : Fin 2, ∑ b : Fin 2, hessGaussianEntry α a b x * u a * u b =
      2 * Real.pi * α * (2 * Real.pi * α * ⟪x, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) * gaussianFn α x := by
  have hinner : ⟪x, u⟫_ℝ = x 0 * u 0 + x 1 * u 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hinner, hnorm]
  simp only [hessGaussianEntry_def, ↓reduceIte, Fin.reduceEq]; ring

/-- The auxiliary lattice sum `Ψ_{α,v}(u) = ∑_{x ∈ A₂} ⟪x + u, v⟫² exp (-(π / α) ‖x + u‖²)`
from `def:Psia`. -/
noncomputable def psiSum (α : ℝ) (v u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' x : hexSubmodule,
    ⟪(x : EuclideanSpace ℝ (Fin 2)) + u, v⟫_ℝ ^ 2 *
      Real.exp (-(Real.pi / α) * ‖(x : EuclideanSpace ℝ (Fin 2)) + u‖ ^ 2)

theorem psiSum_def (α : ℝ) (v u : EuclideanSpace ℝ (Fin 2)) :
    psiSum α v u = ∑' x : hexSubmodule,
      ⟪(x : EuclideanSpace ℝ (Fin 2)) + u, v⟫_ℝ ^ 2 *
        Real.exp (-(Real.pi / α) * ‖(x : EuclideanSpace ℝ (Fin 2)) + u‖ ^ 2) := by rfl

/-- Nonnegativity of `psiSum α v u`. -/
theorem psiSum_nonneg (α : ℝ) (v u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ psiSum α v u := by
  rw [psiSum_def]; exact tsum_nonneg fun x ↦ by positivity

/-- `hexSubmodule`-periodicity of `psiSum α v`. -/
theorem psiSum_periodic (α : ℝ) (v u : EuclideanSpace ℝ (Fin 2)) (y : hexSubmodule) :
    psiSum α v (u + (y : EuclideanSpace ℝ (Fin 2))) = psiSum α v u := by
  rw [psiSum_def, psiSum_def]
  let e : hexSubmodule ≃ hexSubmodule := Equiv.addRight (-y)
  rw [← e.tsum_eq]
  congr 1; ext x
  have h : ((e x : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) +
      (u + (y : EuclideanSpace ℝ (Fin 2))) = (x : EuclideanSpace ℝ (Fin 2)) + u := by
    change ((x : EuclideanSpace ℝ (Fin 2)) + -(y : EuclideanSpace ℝ (Fin 2))) + _ = _
    abel
  rw [h]

/-- Dual-lattice analogue `∑_{k ∈ Â₂} ⟪k + ω, v⟫² exp (-(π / α) ‖k + ω‖²)` occurring in
Section 3.2 and the Remark after Proposition 2.8. -/
noncomputable def psiDualSum (α : ℝ) (v ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' k : dualHexSubmodule,
    ⟪(k : EuclideanSpace ℝ (Fin 2)) + ω, v⟫_ℝ ^ 2 *
      Real.exp (-(Real.pi / α) * ‖(k : EuclideanSpace ℝ (Fin 2)) + ω‖ ^ 2)

theorem psiDualSum_def (α : ℝ) (v ω : EuclideanSpace ℝ (Fin 2)) :
    psiDualSum α v ω = ∑' k : dualHexSubmodule,
      ⟪(k : EuclideanSpace ℝ (Fin 2)) + ω, v⟫_ℝ ^ 2 *
        Real.exp (-(Real.pi / α) * ‖(k : EuclideanSpace ℝ (Fin 2)) + ω‖ ^ 2) := by rfl

/-- Nonnegativity of `psiDualSum α v ω`. -/
theorem psiDualSum_nonneg (α : ℝ) (v ω : EuclideanSpace ℝ (Fin 2)) : 0 ≤ psiDualSum α v ω := by
  rw [psiDualSum_def]; exact tsum_nonneg fun k ↦ by positivity

/-- `dualHexSubmodule`-periodicity of `psiDualSum α v`. -/
theorem psiDualSum_periodic (α : ℝ) (v ω : EuclideanSpace ℝ (Fin 2)) (m : dualHexSubmodule) :
    psiDualSum α v (ω + (m : EuclideanSpace ℝ (Fin 2))) = psiDualSum α v ω := by
  rw [psiDualSum_def, psiDualSum_def]
  let e : dualHexSubmodule ≃ dualHexSubmodule := Equiv.addRight (-m)
  rw [← e.tsum_eq]
  congr 1; ext k
  have h : ((e k : dualHexSubmodule) : EuclideanSpace ℝ (Fin 2)) +
      (ω + (m : EuclideanSpace ℝ (Fin 2))) = (k : EuclideanSpace ℝ (Fin 2)) + ω := by
    change ((k : EuclideanSpace ℝ (Fin 2)) + -(m : EuclideanSpace ℝ (Fin 2))) + _ = _
    abel
  rw [h]

/-- Rotation equivalence identifying `psiDualSum` on `Â₂` with `psiSum` on `A₂` via `planarRot90`.
-/
theorem psiDualSum_eq_psiSum (α : ℝ) (v ω : EuclideanSpace ℝ (Fin 2)) :
    psiDualSum α v ω = psiSum α (planarRot90.symm v) (planarRot90.symm ω) := by
  rw [psiDualSum_def, psiSum_def]
  let e : hexSubmodule ≃ dualHexSubmodule :=
    { toFun := fun x ↦ ⟨planarRot90 (x : EuclideanSpace ℝ (Fin 2)),
        mem_dualHexSubmodule_iff.mpr (by simp)⟩
      invFun := fun k ↦ ⟨planarRot90.symm (k : EuclideanSpace ℝ (Fin 2)),
        mem_dualHexSubmodule_iff.mp k.2⟩
      left_inv := fun x ↦ Subtype.ext (planarRot90.symm_apply_apply _)
      right_inv := fun k ↦ Subtype.ext (planarRot90.apply_symm_apply _) }
  rw [← e.tsum_eq]
  congr 1; ext x
  have hadd : (e x : EuclideanSpace ℝ (Fin 2)) + ω =
      planarRot90 ((x : EuclideanSpace ℝ (Fin 2)) + planarRot90.symm ω) := by
    change planarRot90 (x : EuclideanSpace ℝ (Fin 2)) + ω = _
    rw [map_add, planarRot90.apply_symm_apply]
  have hnorm : ‖(e x : EuclideanSpace ℝ (Fin 2)) + ω‖ =
      ‖(x : EuclideanSpace ℝ (Fin 2)) + planarRot90.symm ω‖ := by
    rw [hadd, planarRot90.norm_map]
  have hinner : ⟪(e x : EuclideanSpace ℝ (Fin 2)) + ω, v⟫_ℝ =
      ⟪(x : EuclideanSpace ℝ (Fin 2)) + planarRot90.symm ω, planarRot90.symm v⟫_ℝ := by
    conv_lhs => rw [hadd, ← planarRot90.apply_symm_apply v]
    exact planarRot90.inner_map_map _ _
  rw [hnorm, hinner]

end BasicDefs

/-! ### 2D Schwartz Gaussian derivatives, Fourier transforms, and Poisson summation -/

section FourierAndPoisson

private lemma gaussian_param_re_pos {α : ℝ} (hα : 0 < α) :
    0 < (((Real.pi * α : ℝ) : ℂ)).re := by
  simpa using mul_pos Real.pi_pos hα

private noncomputable def schwartzGaussian2D {α : ℝ} (hα : 0 < α) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (gaussian_param_re_pos hα)

private lemma schwartzGaussian2D_apply {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin 2)) :
    schwartzGaussian2D hα x = (gaussianFn α x : ℂ) := by
  rw [schwartzGaussian2D, SchwartzMap.gaussian_apply, gaussianFn_def, Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma re_ofReal_mul_cexp_two_pi_I (r t : ℝ) :
    ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))).re =
      r * Real.cos (2 * Real.pi * t) := by
  have hexp : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]

private lemma hasDerivAt_cexp_neg_mul_norm_sq_add_smul (b : ℂ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-b * (‖x + t • v‖ : ℂ) ^ 2))
      ((-2 * b * (⟪x, v⟫_ℝ : ℂ)) * Complex.exp (-b * (‖x‖ : ℂ) ^ 2)) 0 := by
  have hfun : (fun t : ℝ ↦ -b * (‖x + t • v‖ : ℂ) ^ 2) =
      fun t : ℝ ↦ -b * ((‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * t + ‖v‖ ^ 2 * t ^ 2 : ℝ) : ℂ) := by
    ext t
    have hsq : ‖x + t • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * t + ‖v‖ ^ 2 * t ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [← Complex.ofReal_pow, hsq]
  have hpoly : HasDerivAt (fun t : ℝ ↦ ‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * t + ‖v‖ ^ 2 * t ^ 2)
      (2 * ⟪x, v⟫_ℝ) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪x, v⟫_ℝ)).const_add (‖x‖ ^ 2)
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖v‖ ^ 2)
    exact (h1.add h2).congr_deriv (by ring)
  have harg : HasDerivAt (fun t : ℝ ↦ -b * (‖x + t • v‖ : ℂ) ^ 2)
      (-2 * b * (⟪x, v⟫_ℝ : ℂ)) 0 := by
    rw [hfun]
    exact (hpoly.ofReal_comp.const_mul (-b)).congr_deriv (by push_cast; ring)
  have hexp := harg.cexp
  simp only [zero_smul, add_zero] at hexp
  exact hexp.congr_deriv (by ring)

private lemma lineDerivOp_gaussian_apply {b : ℂ} (hb : 0 < b.re)
    (v x : EuclideanSpace ℝ (Fin 2)) :
    (∂_{v} (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) hb)) x =
      (-2 * b * (⟪x, v⟫_ℝ : ℂ)) * Complex.exp (-b * (‖x‖ : ℂ) ^ 2) := by
  rw [SchwartzMap.lineDerivOp_apply]
  have hd : HasLineDerivAt ℝ (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) hb : _ → ℂ)
      ((-2 * b * (⟪x, v⟫_ℝ : ℂ)) * Complex.exp (-b * (‖x‖ : ℂ) ^ 2)) x v := by
    change HasDerivAt (fun t : ℝ ↦ SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) hb
      (x + t • v)) _ 0
    simp_rw [SchwartzMap.gaussian_apply]
    exact hasDerivAt_cexp_neg_mul_norm_sq_add_smul b x v
  exact hd.lineDeriv

private lemma lineDerivOp_lineDerivOp_gaussian_apply {b : ℂ} (hb : 0 < b.re)
    (w v x : EuclideanSpace ℝ (Fin 2)) :
    (∂_{w} (∂_{v} (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) hb))) x =
      2 * b * (2 * b * (⟪x, w⟫_ℝ : ℂ) * (⟪x, v⟫_ℝ : ℂ) - (⟪w, v⟫_ℝ : ℂ)) *
        Complex.exp (-b * (‖x‖ : ℂ) ^ 2) := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    ∂_{v} (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) hb)
  change (∂_{w} g) x = _
  rw [SchwartzMap.lineDerivOp_apply]
  have hd : HasLineDerivAt ℝ (g : EuclideanSpace ℝ (Fin 2) → ℂ)
      (2 * b * (2 * b * (⟪x, w⟫_ℝ : ℂ) * (⟪x, v⟫_ℝ : ℂ) - (⟪w, v⟫_ℝ : ℂ)) *
        Complex.exp (-b * (‖x‖ : ℂ) ^ 2)) x w := by
    change HasDerivAt (fun t : ℝ ↦ g (x + t • w)) _ 0
    simp_rw [g, lineDerivOp_gaussian_apply hb v]
    have hlin_real : HasDerivAt (fun t : ℝ ↦ ⟪x + t • w, v⟫_ℝ) ⟪w, v⟫_ℝ 0 := by
      have hfun : (fun t : ℝ ↦ ⟪x + t • w, v⟫_ℝ) = fun t : ℝ ↦ ⟪x, v⟫_ℝ + t * ⟪w, v⟫_ℝ := by
        ext t; rw [inner_add_left, real_inner_smul_left]
      rw [hfun]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const ⟪w, v⟫_ℝ).const_add ⟪x, v⟫_ℝ).congr_deriv
        (by ring)
    have hmul := (hlin_real.ofReal_comp.const_mul (-2 * b)).mul
      (hasDerivAt_cexp_neg_mul_norm_sq_add_smul b x w)
    simp only [zero_smul, add_zero] at hmul
    exact hmul.congr_deriv (by ring)
  exact hd.lineDeriv

/-- 2D Gaussian Fourier transform (`eq:hPa`):
`𝓕 (x ↦ exp (-π α ‖x‖²)) k = α⁻¹ * exp (-π α⁻¹ ‖k‖²)`. -/
theorem fourier_gaussianFn {α : ℝ} (hα : 0 < α) (k : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (gaussianFn α x : ℂ)) k =
      ((α⁻¹ * gaussianFn α⁻¹ k : ℝ) : ℂ) := by
  have hb : 0 < (((Real.pi * α : ℝ) : ℂ)).re := gaussian_param_re_pos hα
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (gaussianFn α x : ℂ)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x; rw [gaussianFn_def, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hfun, fourier_gaussian_innerProductSpace hb k]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / 2 : ℂ) = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [hfin, Complex.cpow_one, gaussianFn_def]
  push_cast
  congr 1
  · field_simp [hpi, hαc]
  · congr 1; field_simp [hpi, hαc]

private noncomputable def schwartzHessGaussian {α : ℝ} (hα : 0 < α) (a b : Fin 2) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ∂_{EuclideanSpace.single a (1 : ℝ)} (∂_{EuclideanSpace.single b (1 : ℝ)} (schwartzGaussian2D hα))

private lemma inner_single_one_fin2 (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x i := by
  rw [EuclideanSpace.inner_single_right]; simp

private lemma inner_single_one_single_one (a b : Fin 2) :
    ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
      if a = b then 1 else 0 := by
  rw [inner_single_one_fin2]
  fin_cases a <;> fin_cases b <;> simp [EuclideanSpace.single]

private lemma schwartzHessGaussian_apply {α : ℝ} (hα : 0 < α) (a b : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    schwartzHessGaussian hα a b x = (hessGaussianEntry α a b x : ℂ) := by
  rw [schwartzHessGaussian, schwartzGaussian2D, lineDerivOp_lineDerivOp_gaussian_apply,
    inner_single_one_fin2, inner_single_one_fin2, inner_single_one_single_one,
    hessGaussianEntry_def, gaussianFn_def]
  have hexp : Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) =
      (Real.exp (-Real.pi * α * ‖x‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp]
  split_ifs <;> simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
    Complex.ofReal_one, Complex.ofReal_zero] <;> ring

private lemma coe_schwartzHessGaussian {α : ℝ} (hα : 0 < α) (a b : Fin 2) :
    ((schwartzHessGaussian hα a b : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
      EuclideanSpace ℝ (Fin 2) → ℂ) = fun x ↦ (hessGaussianEntry α a b x : ℂ) :=
  funext (schwartzHessGaussian_apply hα a b)

private lemma fourier_schwartzGaussian2D_apply {α : ℝ} (hα : 0 < α)
    (k : EuclideanSpace ℝ (Fin 2)) :
    (𝓕 (schwartzGaussian2D hα) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) k =
      ((α⁻¹ * gaussianFn α⁻¹ k : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe]
  have hcoe : ((schwartzGaussian2D hα : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
      EuclideanSpace ℝ (Fin 2) → ℂ) = fun x ↦ (gaussianFn α x : ℂ) :=
    funext (schwartzGaussian2D_apply hα)
  rw [hcoe, fourier_gaussianFn hα k]

/-- Fourier transform of the Gaussian Hessian entry (`Section 3.2 Step 3`):
`𝓕 (∂²_{ab} G_α) k = -4 π² α⁻¹ G_{α⁻¹}(k) k_a k_b`. -/
theorem fourier_hessGaussianEntry {α : ℝ} (hα : 0 < α) (a b : Fin 2)
    (k : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (hessGaussianEntry α a b x : ℂ)) k =
      -4 * Real.pi ^ 2 * ((α⁻¹ * gaussianFn α⁻¹ k * k a * k b : ℝ) : ℂ) := by
  rw [← coe_schwartzHessGaussian hα a b, ← SchwartzMap.fourier_coe, schwartzHessGaussian,
    SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, fourier_schwartzGaussian2D_apply hα k,
    inner_single_one_fin2, inner_single_one_fin2, Complex.real_smul]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_inv]
  ring

/-- Summability of `hessGaussianEntry α a b` over `hexSubmodule`. -/
theorem summable_hessGaussianEntry {α : ℝ} (hα : 0 < α) (a b : Fin 2) :
    Summable fun x : hexSubmodule ↦
      hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2)) := by
  have hre := Complex.reCLM.summable
    (ZLattice.summable_poisson_left hexSubmodule (schwartzHessGaussian hα a b) 0)
  refine hre.congr fun x ↦ ?_
  rw [Complex.reCLM_apply, zero_add, schwartzHessGaussian_apply, Complex.ofReal_re]

/-- Summability of the cosine-modulated Gaussian Hessian over `hexSubmodule`. -/
theorem summable_hessGaussianEntry_cos {α : ℝ} (hα : 0 < α) (a b : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    Summable fun x : hexSubmodule ↦
      hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2)) *
        Real.cos (2 * Real.pi * ⟪(x : EuclideanSpace ℝ (Fin 2)), ω⟫_ℝ) := by
  have hnorm := ZLattice.summable_norm_poisson_left hexSubmodule (schwartzHessGaussian hα a b) 0
  refine Summable.of_norm_bounded hnorm fun x ↦ ?_
  rw [zero_add, schwartzHessGaussian_apply, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul]
  calc |hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2))| *
        |Real.cos (2 * Real.pi * ⟪(x : EuclideanSpace ℝ (Fin 2)), ω⟫_ℝ)|
      ≤ |hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2))| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2))| := mul_one _

private lemma fourier_schwartzHessGaussian_apply {α : ℝ} (hα : 0 < α) (a b : Fin 2)
    (k : EuclideanSpace ℝ (Fin 2)) :
    (𝓕 (schwartzHessGaussian hα a b) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) k =
      ((-4 * Real.pi ^ 2 * α⁻¹ * (gaussianFn α⁻¹ k * k a * k b) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe, coe_schwartzHessGaussian, fourier_hessGaussianEntry hα a b]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_inv]
  ring

/-- Summability of the dual-side quadratic Gaussian sum `G_{α⁻¹}(k + ω) (k + ω)_a (k + ω)_b`
over `dualHexSubmodule`. -/
theorem summable_dual_gaussianFn_mul_coord {α : ℝ} (hα : 0 < α) (a b : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    Summable fun k : dualHexSubmodule ↦
      gaussianFn α⁻¹ ((k : EuclideanSpace ℝ (Fin 2)) + ω) *
        ((k : EuclideanSpace ℝ (Fin 2)) + ω) a *
        ((k : EuclideanSpace ℝ (Fin 2)) + ω) b := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := 𝓕 (schwartzHessGaussian hα a b)
  have hfactor := (Complex.reCLM.summable
    (ZLattice.summable_poisson_left dualHexSubmodule g ω)).mul_left (-4 * Real.pi ^ 2 * α⁻¹)⁻¹
  have hne : -4 * Real.pi ^ 2 * α⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) (inv_ne_zero hα.ne')
  refine hfactor.congr fun k ↦ ?_
  dsimp only [g]
  rw [Complex.reCLM_apply, fourier_schwartzHessGaussian_apply hα a b, Complex.ofReal_re,
    add_comm ω (k : EuclideanSpace ℝ (Fin 2)), inv_mul_cancel_left₀ hne]

/-- Poisson summation for the Gaussian Hessian on `hexSubmodule` (`Section 3.2 Step 3`):
`∑_{x ∈ A₂} ∂²_{ab} G_α(x) cos(2π ⟪x, ω⟫) =
  -4 π² α⁻¹ ∑_{k ∈ Â₂} G_{α⁻¹}(k + ω) (k + ω)_a (k + ω)_b`. -/
theorem tsum_hessGaussianEntry_cos {α : ℝ} (hα : 0 < α) (a b : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    ∑' x : hexSubmodule,
      hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2)) *
        Real.cos (2 * Real.pi * ⟪(x : EuclideanSpace ℝ (Fin 2)), ω⟫_ℝ) =
      -4 * Real.pi ^ 2 * α⁻¹ *
        ∑' k : dualHexSubmodule,
          gaussianFn α⁻¹ ((k : EuclideanSpace ℝ (Fin 2)) + ω) *
            ((k : EuclideanSpace ℝ (Fin 2)) + ω) a *
            ((k : EuclideanSpace ℝ (Fin 2)) + ω) b := by
  let f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := schwartzHessGaussian hα a b
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := 𝓕 f
  have hpois := SchwartzMap.tsum_eq_tsum_dual_fourier (L := dualHexSubmodule) g ω
  rw [covolume_dualHexSubmodule, Complex.ofReal_one, inv_one, one_mul] at hpois
  have hfg : ∀ x : EuclideanSpace ℝ (Fin 2),
      𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) x = (hessGaussianEntry α a b x : ℂ) := by
    intro x
    rw [← SchwartzMap.fourier_coe]
    have hinv : (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) x = f (-x) := by
      have h1 := SchwartzMap.fourierInv_apply_eq_fourier_neg g (-x)
      rw [neg_neg] at h1
      rw [← h1]
      dsimp only [g]
      rw [FourierPair.fourierInv_fourier_eq]
    rw [hinv]
    dsimp only [f]
    rw [schwartzHessGaussian_apply, hessGaussianEntry_neg]
  have hre := congrArg Complex.re hpois
  rw [Complex.re_tsum (ZLattice.summable_poisson_left dualHexSubmodule g ω),
    Complex.re_tsum (ZLattice.summable_poisson_right dualHexSubmodule g ω)] at hre
  have hL : (∑' k : dualHexSubmodule, (g (ω + (k : EuclideanSpace ℝ (Fin 2)))).re) =
      -4 * Real.pi ^ 2 * α⁻¹ *
        ∑' k : dualHexSubmodule,
          gaussianFn α⁻¹ ((k : EuclideanSpace ℝ (Fin 2)) + ω) *
            ((k : EuclideanSpace ℝ (Fin 2)) + ω) a *
            ((k : EuclideanSpace ℝ (Fin 2)) + ω) b := by
    rw [← tsum_mul_left]
    congr 1; ext k
    dsimp only [g, f]
    rw [fourier_schwartzHessGaussian_apply hα a b, Complex.ofReal_re,
      add_comm ω (k : EuclideanSpace ℝ (Fin 2))]
  have hdd : ZLattice.dual dualHexSubmodule = hexSubmodule := ZLattice.dual_dual hexSubmodule
  let e : hexSubmodule ≃ ZLattice.dual dualHexSubmodule :=
    { toFun := fun x ↦ ⟨x.1, hdd.symm ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hdd ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hR : (∑' m : ZLattice.dual dualHexSubmodule,
      (𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) (m : EuclideanSpace ℝ (Fin 2)) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪ω, (m : EuclideanSpace ℝ (Fin 2))⟫_ℝ)).re) =
      ∑' x : hexSubmodule,
        hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2)) *
          Real.cos (2 * Real.pi * ⟪(x : EuclideanSpace ℝ (Fin 2)), ω⟫_ℝ) := by
    rw [← e.tsum_eq]
    congr 1; ext x
    have hxe : ((e x : ZLattice.dual dualHexSubmodule) : EuclideanSpace ℝ (Fin 2)) =
        (x : EuclideanSpace ℝ (Fin 2)) := rfl
    rw [hxe, hfg, re_ofReal_mul_cexp_two_pi_I, real_inner_comm]
  linarith [hre, hL, hR]

private noncomputable def schwartzQuadGaussian {α : ℝ} (hα : 0 < α)
    (v : EuclideanSpace ℝ (Fin 2)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (inner ℝ · v)
    (SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (schwartzGaussian2D (inv_pos.mpr hα)))

private lemma schwartzQuadGaussian_apply {α : ℝ} (hα : 0 < α)
    (v x : EuclideanSpace ℝ (Fin 2)) :
    schwartzQuadGaussian hα v x =
      ((⟪x, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  have ht : (inner ℝ · v : EuclideanSpace ℝ (Fin 2) → ℝ).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left v
  rw [schwartzQuadGaussian, SchwartzMap.smulLeftCLM_apply_apply ht,
    SchwartzMap.smulLeftCLM_apply_apply ht, schwartzGaussian2D_apply (inv_pos.mpr hα),
    gaussianFn_def, Complex.real_smul, Complex.real_smul]
  have hexp : -Real.pi * α⁻¹ * ‖x‖ ^ 2 = -(Real.pi / α) * ‖x‖ ^ 2 := by ring
  rw [hexp]; push_cast; ring

private lemma coe_schwartzQuadGaussian {α : ℝ} (hα : 0 < α) (v : EuclideanSpace ℝ (Fin 2)) :
    ((schwartzQuadGaussian hα v : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =
      fun x ↦ ((⟪x, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖x‖ ^ 2) : ℝ) : ℂ) :=
  funext (schwartzQuadGaussian_apply hα v)

/-- Summability of the defining series of `psiSum α v u` for `α > 0`. -/
theorem summable_psiSum_term {α : ℝ} (hα : 0 < α) (v u : EuclideanSpace ℝ (Fin 2)) :
    Summable fun x : hexSubmodule ↦
      ⟪(x : EuclideanSpace ℝ (Fin 2)) + u, v⟫_ℝ ^ 2 *
        Real.exp (-(Real.pi / α) * ‖(x : EuclideanSpace ℝ (Fin 2)) + u‖ ^ 2) := by
  have hre := Complex.reCLM.summable
    (ZLattice.summable_poisson_left hexSubmodule (schwartzQuadGaussian hα v) u)
  refine hre.congr fun x ↦ ?_
  rw [Complex.reCLM_apply, schwartzQuadGaussian_apply, Complex.ofReal_re,
    add_comm u (x : EuclideanSpace ℝ (Fin 2))]

/-- Summability of the defining series of `psiDualSum α v ω` for `α > 0`. -/
theorem summable_psiDualSum_term {α : ℝ} (hα : 0 < α) (v ω : EuclideanSpace ℝ (Fin 2)) :
    Summable fun k : dualHexSubmodule ↦
      ⟪(k : EuclideanSpace ℝ (Fin 2)) + ω, v⟫_ℝ ^ 2 *
        Real.exp (-(Real.pi / α) * ‖(k : EuclideanSpace ℝ (Fin 2)) + ω‖ ^ 2) := by
  have hre := Complex.reCLM.summable
    (ZLattice.summable_poisson_left dualHexSubmodule (schwartzQuadGaussian hα v) ω)
  refine hre.congr fun k ↦ ?_
  rw [Complex.reCLM_apply, schwartzQuadGaussian_apply, Complex.ofReal_re,
    add_comm ω (k : EuclideanSpace ℝ (Fin 2))]

/-- 2D Fourier transform of the quadratic-weighted Gaussian
`x ↦ ⟪x, v⟫² exp (-(π / α) ‖x‖²)` (`PoissonPsia` Step 1):
`𝓕 (x ↦ ⟪x, v⟫² exp (-(π / α) ‖x‖²)) k =
  (α² / (2π)) (‖v‖² - 2π α ⟪k, v⟫²) exp (-π α ‖k‖²)`. -/
theorem fourier_inner_sq_gaussianFn_inv {α : ℝ} (hα : 0 < α)
    (v k : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((⟪x, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖x‖ ^ 2) : ℝ) : ℂ)) k =
      (((α ^ 2 / (2 * Real.pi)) * (‖v‖ ^ 2 - 2 * Real.pi * α * ⟪k, v⟫_ℝ ^ 2) *
        gaussianFn α k : ℝ) : ℂ) := by
  rw [← coe_schwartzQuadGaussian hα v, ← SchwartzMap.fourier_coe]
  have hFgauss : (𝓕 (schwartzGaussian2D (inv_pos.mpr hα)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) =
      (α : ℂ) • schwartzGaussian2D hα := by
    ext y
    rw [fourier_schwartzGaussian2D_apply (inv_pos.mpr hα) y, inv_inv, smul_apply,
      schwartzGaussian2D_apply hα y, smul_eq_mul, Complex.ofReal_mul]
  have hcomm : ∀ (c : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)),
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (c • φ) =
        c • SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) φ := by
    intro c φ; ext x
    have ht : (inner ℝ · v : EuclideanSpace ℝ (Fin 2) → ℝ).HasTemperateGrowth :=
      Function.hasTemperateGrowth_inner_left v
    rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, smul_comm]
  have h1 : ∂_{v} (∂_{v} (𝓕 (schwartzGaussian2D (inv_pos.mpr hα)))) =
      (-(2 * Real.pi * Complex.I)) ^ 2 • 𝓕 (schwartzQuadGaussian hα v) := by
    rw [SchwartzMap.lineDerivOp_fourier_eq, SchwartzMap.lineDerivOp_fourier_eq, hcomm,
      FourierSMul.fourier_smul, FourierSMul.fourier_smul, smul_smul, sq]
    rfl
  have h2 : (∂_{v} (∂_{v} ((α : ℂ) • schwartzGaussian2D hα))) k =
      (α : ℂ) * (2 * ((Real.pi * α : ℝ) : ℂ) *
        (2 * ((Real.pi * α : ℝ) : ℂ) * (⟪k, v⟫_ℝ : ℂ) * (⟪k, v⟫_ℝ : ℂ) -
          (⟪v, v⟫_ℝ : ℂ)) * (gaussianFn α k : ℂ)) := by
    rw [LineDerivSMul.lineDerivOp_smul, LineDerivSMul.lineDerivOp_smul, smul_apply, smul_eq_mul]
    congr 1
    rw [schwartzGaussian2D, lineDerivOp_lineDerivOp_gaussian_apply, gaussianFn_def,
      Complex.ofReal_exp]
    have hexp : -(((Real.pi * α : ℝ) : ℂ)) * (‖k‖ : ℂ) ^ 2 =
        ((-Real.pi * α * ‖k‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp]
  have heq : (-(2 * Real.pi * Complex.I)) ^ 2 * (𝓕 (schwartzQuadGaussian hα v)) k =
      (α : ℂ) * (2 * ((Real.pi * α : ℝ) : ℂ) *
        (2 * ((Real.pi * α : ℝ) : ℂ) * (⟪k, v⟫_ℝ : ℂ) * (⟪k, v⟫_ℝ : ℂ) -
          (⟪v, v⟫_ℝ : ℂ)) * (gaussianFn α k : ℂ)) := by
    have hval := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) ↦ f k) h1
    rw [hFgauss, h2, smul_apply, smul_eq_mul] at hval
    exact hval.symm
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hcoeff_ne : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 ≠ 0 := by
    rw [hcoeff]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))
  apply mul_left_cancel₀ hcoeff_ne
  rw [heq, hcoeff, real_inner_self_eq_norm_sq]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  field_simp [hpi]; ring

/-- Summability of the nonzero dual-lattice terms in the Poisson expansion of `psiSum`. -/
theorem summable_psiSum_poisson_term {α : ℝ} (hα : 0 < α)
    (v u : EuclideanSpace ℝ (Fin 2)) :
    Summable fun k : {k : dualHexSubmodule // k ≠ 0} ↦
      (1 - 2 * Real.pi * α * ⟪(k.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ ^ 2) *
        gaussianFn α (k.1 : EuclideanSpace ℝ (Fin 2)) *
        Real.cos (2 * Real.pi * ⟪u, (k.1 : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
  let f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := schwartzQuadGaussian hα v
  have hnorm_g := ZLattice.summable_norm_poisson_left dualHexSubmodule (schwartzGaussian2D hα) 0
  have hfull : Summable fun k : dualHexSubmodule ↦
      (1 - 2 * Real.pi * α * ⟪(k : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ ^ 2) *
        gaussianFn α (k : EuclideanSpace ℝ (Fin 2)) *
        Real.cos (2 * Real.pi * ⟪u, (k : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
    have hcoeff_ne : α ^ 2 / (2 * Real.pi) ≠ 0 := by positivity [Real.pi_pos, hα]
    have hquad_summ := (Complex.reCLM.summable
      (ZLattice.summable_poisson_right hexSubmodule f u)).mul_left (α ^ 2 / (2 * Real.pi))⁻¹
    have hgauss_summ : Summable fun k : dualHexSubmodule ↦
        (1 - ‖v‖ ^ 2) * gaussianFn α (k : EuclideanSpace ℝ (Fin 2)) *
          Real.cos (2 * Real.pi * ⟪u, (k : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
      refine Summable.of_norm_bounded (hnorm_g.mul_left |1 - ‖v‖ ^ 2|) fun k ↦ ?_
      rw [zero_add, schwartzGaussian2D_apply, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_mul]
      calc |1 - ‖v‖ ^ 2| * |gaussianFn α (k : EuclideanSpace ℝ (Fin 2))| *
            |Real.cos (2 * Real.pi * ⟪u, (k : EuclideanSpace ℝ (Fin 2))⟫_ℝ)|
          ≤ |1 - ‖v‖ ^ 2| * |gaussianFn α (k : EuclideanSpace ℝ (Fin 2))| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = |1 - ‖v‖ ^ 2| * |gaussianFn α (k : EuclideanSpace ℝ (Fin 2))| := mul_one _
    refine (hquad_summ.add hgauss_summ).congr fun k ↦ ?_
    dsimp only [f]
    rw [Complex.reCLM_apply, coe_schwartzQuadGaussian, fourier_inner_sq_gaussianFn_inv hα v,
      re_ofReal_mul_cexp_two_pi_I, mul_assoc, mul_assoc, inv_mul_cancel_left₀ hcoeff_ne]
    ring
  exact hfull.comp_injective Subtype.val_injective

/-- Summability of the nonzero dual-lattice terms in the Poisson expansion of
`psiSum α v u - psiSum α v 0`. -/
theorem summable_psiSum_sub_zero_poisson_term {α : ℝ} (hα : 0 < α)
    (v u : EuclideanSpace ℝ (Fin 2)) :
    Summable fun k : {k : dualHexSubmodule // k ≠ 0} ↦
      (2 * Real.pi * α * ⟪(k.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ ^ 2 - 1) *
        gaussianFn α (k.1 : EuclideanSpace ℝ (Fin 2)) *
        (1 - Real.cos (2 * Real.pi * ⟪u, (k.1 : EuclideanSpace ℝ (Fin 2))⟫_ℝ)) := by
  refine ((summable_psiSum_poisson_term hα v u).sub
    (summable_psiSum_poisson_term hα v 0)).congr fun k ↦ ?_
  simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one]; ring

/-- Poisson summation representation of `psiSum α v u` (`PoissonPsia` Step 1):
for `α > 0` and unit vector `v`,
`Ψ_{α,v}(u) = (α² / (2π)) (1 + ∑_{k ∈ Â₂ \ {0}} (1 - 2π α ⟪k, v⟫²) G_α(k) cos(2π ⟪u, k⟫))`. -/
theorem psiSum_eq_poisson {α : ℝ} (hα : 0 < α) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    psiSum α v u =
      (α ^ 2 / (2 * Real.pi)) *
        (1 + ∑' k : {k : dualHexSubmodule // k ≠ 0},
          (1 - 2 * Real.pi * α * ⟪(k.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ ^ 2) *
            gaussianFn α (k.1 : EuclideanSpace ℝ (Fin 2)) *
            Real.cos (2 * Real.pi * ⟪u, (k.1 : EuclideanSpace ℝ (Fin 2))⟫_ℝ)) := by
  let f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := schwartzQuadGaussian hα v
  have hpois := SchwartzMap.tsum_eq_tsum_dual_fourier (L := hexSubmodule) f u
  rw [covolume_hexSubmodule, Complex.ofReal_one, inv_one, one_mul] at hpois
  have hre := congrArg Complex.re hpois
  rw [Complex.re_tsum (ZLattice.summable_poisson_left hexSubmodule f u),
    Complex.re_tsum (ZLattice.summable_poisson_right hexSubmodule f u)] at hre
  have hL : (∑' x : hexSubmodule, (f (u + (x : EuclideanSpace ℝ (Fin 2)))).re) = psiSum α v u := by
    rw [psiSum_def]; congr 1; ext x; dsimp only [f]
    rw [schwartzQuadGaussian_apply, Complex.ofReal_re, add_comm u (x : EuclideanSpace ℝ (Fin 2))]
  let g : dualHexSubmodule → ℝ := fun k ↦
    (1 - 2 * Real.pi * α * ⟪(k : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ ^ 2) *
      gaussianFn α (k : EuclideanSpace ℝ (Fin 2)) *
      Real.cos (2 * Real.pi * ⟪u, (k : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
  have hR_term : ∀ k : dualHexSubmodule,
      (𝓕 (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k : EuclideanSpace ℝ (Fin 2)) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪u, (k : EuclideanSpace ℝ (Fin 2))⟫_ℝ)).re =
        (α ^ 2 / (2 * Real.pi)) * g k := by
    intro k
    dsimp only [f, g]
    rw [coe_schwartzQuadGaussian, fourier_inner_sq_gaussianFn_inv hα v, hv, one_pow,
      re_ofReal_mul_cexp_two_pi_I]
    ring
  have hR : (∑' k : dualHexSubmodule,
      (𝓕 (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k : EuclideanSpace ℝ (Fin 2)) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪u, (k : EuclideanSpace ℝ (Fin 2))⟫_ℝ)).re) =
      (α ^ 2 / (2 * Real.pi)) * ∑' k : dualHexSubmodule, g k := by
    simp_rw [hR_term]; exact tsum_mul_left
  have hg_summ : Summable g := by
    have hcoeff_ne : α ^ 2 / (2 * Real.pi) ≠ 0 := by positivity [Real.pi_pos, hα]
    refine ((Complex.reCLM.summable
      (ZLattice.summable_poisson_right hexSubmodule f u)).mul_left
      (α ^ 2 / (2 * Real.pi))⁻¹).congr fun k ↦ ?_
    rw [Complex.reCLM_apply, hR_term, inv_mul_cancel_left₀ hcoeff_ne]
  have hsplit : ∑' k : dualHexSubmodule, g k =
      g 0 + ∑' k : {k : dualHexSubmodule // k ≠ 0}, g k.1 := by
    have hs := hg_summ.sum_add_tsum_subtype_compl ({0} : Finset dualHexSubmodule)
    rw [Finset.sum_singleton] at hs
    rw [← hs]
    congr 1
    let e : {k : dualHexSubmodule // k ∉ ({0} : Finset dualHexSubmodule)} ≃
        {k : dualHexSubmodule // k ≠ 0} :=
      Equiv.subtypeEquivRight fun k ↦ Finset.notMem_singleton
    exact e.tsum_eq (fun k ↦ g k.1)
  have hg0 : g 0 = 1 := by simp [g, gaussianPot_def]
  rw [← hL, hre, hR, hsplit, hg0]

/-- Poisson difference formula (`PoissonPsia`, L1581-1583):
`Ψ_{α,v}(u) - Ψ_{α,v}(0) =
  (α² / (2π)) ∑_{k ∈ Â₂ \ {0}} (2π α ⟪k, v⟫² - 1) G_α(k) (1 - cos(2π ⟪u, k⟫))`. -/
theorem psiSum_sub_zero_eq_poisson {α : ℝ} (hα : 0 < α) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) (u : EuclideanSpace ℝ (Fin 2)) :
    psiSum α v u - psiSum α v 0 =
      (α ^ 2 / (2 * Real.pi)) *
        ∑' k : {k : dualHexSubmodule // k ≠ 0},
          (2 * Real.pi * α * ⟪(k.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ ^ 2 - 1) *
            gaussianFn α (k.1 : EuclideanSpace ℝ (Fin 2)) *
            (1 - Real.cos (2 * Real.pi * ⟪u, (k.1 : EuclideanSpace ℝ (Fin 2))⟫_ℝ)) := by
  rw [psiSum_eq_poisson hα hv u, psiSum_eq_poisson hα hv 0, ← mul_sub, add_sub_add_left_eq_sub,
    ← (summable_psiSum_poisson_term hα v u).tsum_sub (summable_psiSum_poisson_term hα v 0)]
  congr 1; congr 1; ext k
  simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one]; ring

end FourierAndPoisson

/-! ### Claim C.1 (`wsufirstshell`): counterexample to `48` and sharp `81 / 2` lower bound -/

section FirstDualShellBound

private lemma planarRot60_comm_planarRot90 (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarRot60 (planarRot90 x) =
      planarRot90 (EuclideanGeometry.planarRot60 x) := by
  ext i; fin_cases i <;> simp [EuclideanGeometry.planarRot60_apply, planarRot90_apply] <;> ring

private lemma planarRot60_iter_comm_planarRot90 (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[n]) (planarRot90 x) =
      planarRot90 ((EuclideanGeometry.planarRot60^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      planarRot60_comm_planarRot90]

private lemma planarRot60_iter_one_hexSigma :
    (EuclideanGeometry.planarRot60^[1]) hexSigma = hexTau := by
  ext i; fin_cases i <;> simp [EuclideanGeometry.planarRot60_apply]; ring

private lemma planarRot60_iter_two_hexSigma :
    (EuclideanGeometry.planarRot60^[2]) hexSigma = hexTau - hexSigma := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change EuclideanGeometry.planarRot60 ((EuclideanGeometry.planarRot60^[1]) hexSigma) = _
  rw [planarRot60_iter_one_hexSigma]
  ext i; fin_cases i
  · simp [EuclideanGeometry.planarRot60_apply]; ring_nf; rw [h3]; ring
  · simp [EuclideanGeometry.planarRot60_apply]; ring

private lemma planarRot60_iter_three_eq_neg (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[3]) x = -x := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  ext i
  fin_cases i <;>
    simp [Function.iterate_succ_apply', EuclideanGeometry.planarRot60_apply] <;>
    ring_nf <;> rw [h3_3, h3] <;> ring

private lemma sum_firstDualShell_shellCosWeight_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ s ∈ firstDualShell, shellCosWeight s u =
      4 * ((1 - Real.cos (2 * Real.pi * ⟪u, planarRot90 hexSigma⟫_ℝ)) +
           (1 - Real.cos (2 * Real.pi * ⟪u, planarRot90 hexTau⟫_ℝ)) +
           (1 - Real.cos (2 * Real.pi *
             (⟪u, planarRot90 hexTau⟫_ℝ - ⟪u, planarRot90 hexSigma⟫_ℝ)))) := by
  have hne : planarRot90 hexSigma ≠ 0 := by
    rw [← norm_ne_zero_iff, planarRot90.norm_map, norm_hexSigma]; exact rStar_ne_zero
  rw [firstDualShell_def, sum_regularHexagon hne, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_succ, Function.iterate_zero_apply]
  have h1 : (EuclideanGeometry.planarRot60^[1]) (planarRot90 hexSigma) = planarRot90 hexTau := by
    rw [planarRot60_iter_comm_planarRot90, planarRot60_iter_one_hexSigma]
  have h2 : (EuclideanGeometry.planarRot60^[2]) (planarRot90 hexSigma) =
      planarRot90 hexTau - planarRot90 hexSigma := by
    rw [planarRot60_iter_comm_planarRot90, planarRot60_iter_two_hexSigma, map_sub]
  have h3 : (EuclideanGeometry.planarRot60^[3]) (planarRot90 hexSigma) =
      -(planarRot90 hexSigma) := planarRot60_iter_three_eq_neg _
  have h4 : (EuclideanGeometry.planarRot60^[4]) (planarRot90 hexSigma) =
      -(planarRot90 hexTau) := by
    change (EuclideanGeometry.planarRot60^[3 + 1]) (planarRot90 hexSigma) = _
    rw [Function.iterate_add_apply, planarRot60_iter_three_eq_neg, h1]
  have h5 : (EuclideanGeometry.planarRot60^[5]) (planarRot90 hexSigma) =
      -(planarRot90 hexTau - planarRot90 hexSigma) := by
    change (EuclideanGeometry.planarRot60^[3 + 2]) (planarRot90 hexSigma) = _
    rw [Function.iterate_add_apply, planarRot60_iter_three_eq_neg, h2]
  rw [h1, h2, h3, h4, h5, shellCosWeight_neg_left, shellCosWeight_neg_left,
    shellCosWeight_neg_left]
  simp only [shellCosWeight_def, inner_sub_right]; ring

private lemma cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

private lemma cos_four_pi_div_three_eq : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]; ring

/-- Exact first-dual-shell cosine sum at the Voronoi vertex `hexVoronoiVertex`:
`∑ s ∈ firstDualShell, shellCosWeight s hexVoronoiVertex = 18`. -/
theorem sum_firstDualShell_shellCosWeight_hexVoronoiVertex :
    ∑ s ∈ firstDualShell, shellCosWeight s hexVoronoiVertex = 18 := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht1 : ⟪hexVoronoiVertex, planarRot90 hexSigma⟫_ℝ = 2 / 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hexVoronoiVertex_def, planarRot90_apply, hexSigma_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, neg_zero, mul_zero, zero_add]
    rw [show rStar * (rStar / Real.sqrt 3) = rStar ^ 2 / Real.sqrt 3 by ring, rStar_sq]
    field_simp [h3pos.ne']; linarith [h3sq]
  have ht2 : ⟪hexVoronoiVertex, planarRot90 hexTau⟫_ℝ = 1 / 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hexVoronoiVertex_def, planarRot90_apply, hexTau_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, mul_zero, zero_add]
    rw [show rStar / 2 * (rStar / Real.sqrt 3) = rStar ^ 2 / (2 * Real.sqrt 3) by ring, rStar_sq]
    field_simp [h3pos.ne']; linarith [h3sq]
  rw [sum_firstDualShell_shellCosWeight_eq, ht1, ht2,
    show 2 * Real.pi * (2 / 3 : ℝ) = 4 * Real.pi / 3 by ring,
    show 2 * Real.pi * (1 / 3 : ℝ) = 2 * Real.pi / 3 by ring,
    show 2 * Real.pi * (1 / 3 - 2 / 3 : ℝ) = -(2 * Real.pi / 3) by ring,
    Real.cos_neg, cos_four_pi_div_three_eq, cos_two_pi_div_three_eq]
  norm_num

/-- Counterexample to the constant `48` stated in Claim C.1 (`wsufirstshell`):
`hexVoronoiVertex ∈ hexVoronoiCell`, while
`∑ s ∈ firstDualShell, shellCosWeight s hexVoronoiVertex = 18 < 64 / 3 =
  48 * rStar ^ 2 * ‖hexVoronoiVertex‖ ^ 2`. -/
theorem wsufirstshell_counterexample :
    hexVoronoiVertex ∈ hexVoronoiCell ∧
      ∑ s ∈ firstDualShell, shellCosWeight s hexVoronoiVertex <
        48 * rStar ^ 2 * ‖hexVoronoiVertex‖ ^ 2 := by
  refine ⟨hexVoronoiVertex_mem_hexVoronoiCell, ?_⟩
  rw [sum_firstDualShell_shellCosWeight_hexVoronoiVertex]
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm : ‖hexVoronoiVertex‖ ^ 2 = rStar ^ 2 / 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hexVoronoiVertex_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, div_pow, h3sq]
  rw [hnorm, show 48 * rStar ^ 2 * (rStar ^ 2 / 3) = 16 * rStar ^ 4 by ring, rStar_pow_four]
  norm_num

/-- Sharp Claim C.1 (`wsufirstshell`) lower bound over `hexVoronoiCell`:
for every `u ∈ hexVoronoiCell`,
`(81 / 2) * rStar ^ 2 * ‖u‖ ^ 2 ≤ ∑ s ∈ firstDualShell, shellCosWeight s u`. -/
theorem sum_firstDualShell_shellCosWeight_ge {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ hexVoronoiCell) :
    (81 / 2) * rStar ^ 2 * ‖u‖ ^ 2 ≤ ∑ s ∈ firstDualShell, shellCosWeight s u := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcell := mem_hexVoronoiCell_iff.mp hu
  let t₁ : ℝ := ⟪u, planarRot90 hexSigma⟫_ℝ
  let t₂ : ℝ := ⟪u, planarRot90 hexTau⟫_ℝ
  have ht₁_eq : t₁ = rStar * u 1 := by
    dsimp [t₁]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planarRot90_apply, hexSigma_apply]
  have ht₂_eq : t₂ = -(rStar * Real.sqrt 3 / 2) * u 0 + (rStar / 2) * u 1 := by
    dsimp [t₂]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planarRot90_apply, hexTau_apply]
  have huσ : ⟪u, hexSigma⟫_ℝ = rStar * u 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hexSigma_apply]
  have huτ : ⟪u, hexTau⟫_ℝ = (rStar / 2) * u 0 + (rStar * Real.sqrt 3 / 2) * u 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hexTau_apply]
  have huδ : ⟪u, hexTau - hexSigma⟫_ℝ =
      -(rStar / 2) * u 0 + (rStar * Real.sqrt 3 / 2) * u 1 := by
    rw [inner_sub_right, huτ, huσ]; ring
  have hscale : Real.sqrt 3 * (rStar ^ 2 / 2) = 1 := by rw [rStar_sq]; field_simp [h3pos.ne']
  have h1 : |t₁ + t₂| ≤ 1 := by
    have heq : t₁ + t₂ = Real.sqrt 3 * ⟪u, hexTau - hexSigma⟫_ℝ := by
      rw [ht₁_eq, ht₂_eq, huδ]; ring_nf; rw [h3sq]; ring
    rw [heq, abs_mul, abs_of_pos h3pos, ← hscale]
    exact mul_le_mul_of_nonneg_left hcell.2.2 h3pos.le
  have h2 : |2 * t₂ - t₁| ≤ 1 := by
    have heq : 2 * t₂ - t₁ = -(Real.sqrt 3 * ⟪u, hexSigma⟫_ℝ) := by
      rw [ht₁_eq, ht₂_eq, huσ]; ring
    rw [heq, abs_neg, abs_mul, abs_of_pos h3pos, ← hscale]
    exact mul_le_mul_of_nonneg_left hcell.1 h3pos.le
  have h3 : |2 * t₁ - t₂| ≤ 1 := by
    have heq : 2 * t₁ - t₂ = Real.sqrt 3 * ⟪u, hexTau⟫_ℝ := by
      rw [ht₁_eq, ht₂_eq, huτ]; ring_nf; rw [h3sq]; ring
    rw [heq, abs_mul, abs_of_pos h3pos, ← hscale]
    exact mul_le_mul_of_nonneg_left hcell.2.1 h3pos.le
  have hcos := sum_one_sub_cos_two_pi_triple_ge h1 h2 h3
  have hquad : t₁ ^ 2 + t₂ ^ 2 + (t₂ - t₁) ^ 2 = (3 / 2) * rStar ^ 2 * ‖u‖ ^ 2 := by
    rw [ht₁_eq, ht₂_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; ring_nf; rw [h3sq]; ring
  rw [sum_firstDualShell_shellCosWeight_eq]
  change _ ≤ 4 * ((1 - Real.cos (2 * Real.pi * t₁)) + (1 - Real.cos (2 * Real.pi * t₂)) +
    (1 - Real.cos (2 * Real.pi * (t₂ - t₁))))
  linarith [hcos, hquad]

end FirstDualShellBound

/-! ### Lemma C.1 (`210large`): large-`α` coercivity for `psiSum` and `psiDualSum` -/

section LargeAlphaCoercivity

/-- Periodic `2`-design lower bound for a single hexagonal shell (`prepialphahal`, `pialphahal`):
for `α ≥ 0`, `‖v‖ = 1`, and any `u, k ∈ ℝ²`,
`(1 / 4) * π * ‖k‖² * (α - 2 / (π * ‖k‖²)) * G_α(k) * ∑_{s ∈ regularHexagon k} w_s(u) ≤
  ∑_{s ∈ regularHexagon k} (2π α ⟪s, v⟫² - 1) G_α(s) (1 - cos(2π ⟪u, s⟫))`. -/
theorem sum_regularHexagon_poisson_term_ge {α : ℝ} (hα : 0 ≤ α)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) (u k : EuclideanSpace ℝ (Fin 2)) :
    (1 / 4) * Real.pi * ‖k‖ ^ 2 * (α - 2 / (Real.pi * ‖k‖ ^ 2)) * gaussianFn α k *
        (∑ s ∈ regularHexagon k, shellCosWeight s u) ≤
      ∑ s ∈ regularHexagon k,
        (2 * Real.pi * α * ⟪s, v⟫_ℝ ^ 2 - 1) * gaussianFn α s *
          (1 - Real.cos (2 * Real.pi * ⟪u, s⟫_ℝ)) := by
  by_cases hk : k = 0
  · subst hk
    have hzero : regularHexagon (0 : EuclideanSpace ℝ (Fin 2)) = {0} := by
      ext s
      rw [mem_regularHexagon_iff, Finset.mem_singleton]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hs ↦ ⟨0, hs.symm⟩⟩
      have hn := norm_of_mem_regularHexagon (mem_regularHexagon_iff.mpr ⟨j, hj⟩)
      rw [norm_zero, norm_eq_zero] at hn; exact hn
    rw [hzero, Finset.sum_singleton, Finset.sum_singleton]; simp [shellCosWeight_zero_left]
  · have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hpi_k_ne : Real.pi * ‖k‖ ^ 2 ≠ 0 := by positivity [Real.pi_pos]
    have hrewrite :
        ∑ s ∈ regularHexagon k,
          (2 * Real.pi * α * ⟪s, v⟫_ℝ ^ 2 - 1) * gaussianFn α s *
            (1 - Real.cos (2 * Real.pi * ⟪u, s⟫_ℝ)) =
          gaussianFn α k *
            (Real.pi * α * (∑ s ∈ regularHexagon k, shellCosWeight s u * ⟪s, v⟫_ℝ ^ 2) -
              (1 / 2) * (∑ s ∈ regularHexagon k, shellCosWeight s u)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hns : gaussianFn α s = gaussianFn α k := by
        rw [gaussianFn_def, gaussianFn_def, norm_of_mem_regularHexagon hs]
      rw [hns, shellCosWeight_def]; ring
    have h2d := sum_regularHexagon_shellCosWeight_inner_sq_ge k u v
    rw [hv, one_pow, mul_one] at h2d
    have hpa : 0 ≤ Real.pi * α := mul_nonneg Real.pi_pos.le hα
    have hgauss : 0 ≤ gaussianFn α k := by rw [gaussianFn_def]; positivity
    have hinner_ge :
        ((1 / 4) * Real.pi * α * ‖k‖ ^ 2 - 1 / 2) *
            (∑ s ∈ regularHexagon k, shellCosWeight s u) ≤
          Real.pi * α * (∑ s ∈ regularHexagon k, shellCosWeight s u * ⟪s, v⟫_ℝ ^ 2) -
            (1 / 2) * (∑ s ∈ regularHexagon k, shellCosWeight s u) := by
      linarith [mul_le_mul_of_nonneg_left h2d hpa]
    have hcoeff :
        (1 / 4) * Real.pi * ‖k‖ ^ 2 * (α - 2 / (Real.pi * ‖k‖ ^ 2)) =
          (1 / 4) * Real.pi * α * ‖k‖ ^ 2 - 1 / 2 := by
      field_simp [hpi_k_ne]; ring
    rw [hrewrite, hcoeff]
    linarith [mul_le_mul_of_nonneg_left hinner_ge hgauss]

private lemma planarRot60_mem_hexSubmodule {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ hexSubmodule) :
    EuclideanGeometry.planarRot60 x ∈ hexSubmodule := by
  rcases mem_hexSubmodule_iff.mp hx with ⟨z, rfl⟩
  rw [map_add, map_zsmul, map_zsmul, show EuclideanGeometry.planarRot60 hexSigma = hexTau from
    planarRot60_iter_one_hexSigma]
  have hτ : EuclideanGeometry.planarRot60 hexTau = hexTau - hexSigma := by
    conv_lhs => rw [← planarRot60_iter_one_hexSigma]
    exact planarRot60_iter_two_hexSigma
  rw [hτ, mem_hexSubmodule_iff]
  refine ⟨![-z 1, z 0 + z 1], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, add_smul, smul_sub]; abel

private lemma planarRot60_mem_dualHexSubmodule {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ∈ dualHexSubmodule) : EuclideanGeometry.planarRot60 k ∈ dualHexSubmodule := by
  rw [mem_dualHexSubmodule_iff] at hk ⊢
  have hcomm : planarRot90.symm (EuclideanGeometry.planarRot60 k) =
      EuclideanGeometry.planarRot60 (planarRot90.symm k) := by
    apply planarRot90.injective
    rw [planarRot90.apply_symm_apply, ← planarRot60_comm_planarRot90, planarRot90.apply_symm_apply]
  rw [hcomm]; exact planarRot60_mem_hexSubmodule hk

private lemma planarRot60_iter_mem_dualHexSubmodule (n : ℕ) {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ∈ dualHexSubmodule) :
    (EuclideanGeometry.planarRot60^[n]) k ∈ dualHexSubmodule := by
  induction n with
  | zero => exact hk
  | succ n ih => rw [Function.iterate_succ_apply']; exact planarRot60_mem_dualHexSubmodule ih

private lemma planarRot60_iter_norm (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(EuclideanGeometry.planarRot60^[n]) x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]

private lemma planarRot60_iter_six_eq_id (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[6]) x = x := by
  change (EuclideanGeometry.planarRot60^[3 + 3]) x = x
  rw [Function.iterate_add_apply, planarRot60_iter_three_eq_neg,
    planarRot60_iter_three_eq_neg, neg_neg]

private lemma rStar_le_norm_of_mem_dualHexSubmodule {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ∈ dualHexSubmodule) (hk0 : k ≠ 0) : rStar ≤ ‖k‖ := by
  rw [← planarRot90.symm.norm_map]
  refine rStar_le_norm_of_mem_hexSubmodule (mem_dualHexSubmodule_iff.mp hk) ?_
  intro h0; exact hk0 (planarRot90.symm.injective (by simpa using h0))

private noncomputable def firstDualShellSub : Finset {k : dualHexSubmodule // k ≠ 0} :=
  firstDualShell.attach.map
    ⟨fun s ↦ ⟨⟨s.1, (mem_firstDualShell_iff.mp s.2).1⟩, fun h0 ↦ by
        have hn := (mem_firstDualShell_iff.mp s.2).2
        rw [show s.1 = 0 from congrArg Subtype.val h0, norm_zero] at hn
        exact rStar_ne_zero hn.symm⟩,
      fun s₁ s₂ h ↦ Subtype.ext (congrArg (fun x : {k : dualHexSubmodule // k ≠ 0} ↦
        (x.1 : EuclideanSpace ℝ (Fin 2))) h)⟩

private lemma mem_firstDualShellSub_iff (k : {k : dualHexSubmodule // k ≠ 0}) :
    k ∈ firstDualShellSub ↔ (k.1 : EuclideanSpace ℝ (Fin 2)) ∈ firstDualShell := by
  simp only [firstDualShellSub, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact hs
  · intro hk
    refine ⟨(k.1 : EuclideanSpace ℝ (Fin 2)), hk, ?_⟩
    apply Subtype.ext; apply Subtype.ext; rfl

private lemma sum_firstDualShellSub (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∑ k ∈ firstDualShellSub, F (k.1 : EuclideanSpace ℝ (Fin 2)) =
      ∑ s ∈ firstDualShell, F s := by
  rw [firstDualShellSub, Finset.sum_map]
  exact Finset.sum_attach firstDualShell F

private noncomputable def highDualShellRotMap (n : ℕ)
    (k : {k : {k : dualHexSubmodule // k ≠ 0} // k ∉ firstDualShellSub}) :
    {k : {k : dualHexSubmodule // k ≠ 0} // k ∉ firstDualShellSub} :=
  let v' : EuclideanSpace ℝ (Fin 2) := (EuclideanGeometry.planarRot60^[n]) (k.1.1 : _)
  have hv'_mem : v' ∈ dualHexSubmodule := planarRot60_iter_mem_dualHexSubmodule n k.1.1.2
  have hv'_norm : ‖v'‖ = ‖(k.1.1 : EuclideanSpace ℝ (Fin 2))‖ := planarRot60_iter_norm n _
  ⟨⟨⟨v', hv'_mem⟩, fun h0 ↦ by
      have hval0 : v' = 0 := congrArg Subtype.val h0
      rw [hval0, norm_zero] at hv'_norm
      exact k.1.2 (Subtype.ext (norm_eq_zero.mp hv'_norm.symm))⟩, by
    rw [mem_firstDualShellSub_iff, mem_firstDualShell_iff]
    intro hbad
    apply k.2
    rw [mem_firstDualShellSub_iff, mem_firstDualShell_iff]
    exact ⟨k.1.1.2, hv'_norm ▸ hbad.2⟩⟩

private noncomputable def highDualShellRotEquiv (j : Fin 6) :
    {k : {k : dualHexSubmodule // k ≠ 0} // k ∉ firstDualShellSub} ≃
      {k : {k : dualHexSubmodule // k ≠ 0} // k ∉ firstDualShellSub} where
  toFun := highDualShellRotMap j.val
  invFun := highDualShellRotMap ((6 - j.val) % 6)
  left_inv k := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change (EuclideanGeometry.planarRot60^[(6 - j.val) % 6])
      ((EuclideanGeometry.planarRot60^[j.val]) (k.1.1 : _)) = (k.1.1 : _)
    rw [← Function.iterate_add_apply]
    have hj : j.val < 6 := j.2
    rcases (show (6 - j.val) % 6 + j.val = 0 ∨ (6 - j.val) % 6 + j.val = 6 by omega) with h0 | h6
    · rw [h0]; rfl
    · rw [h6]; exact planarRot60_iter_six_eq_id _
  right_inv k := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change (EuclideanGeometry.planarRot60^[j.val])
      ((EuclideanGeometry.planarRot60^[(6 - j.val) % 6]) (k.1.1 : _)) = (k.1.1 : _)
    rw [← Function.iterate_add_apply]
    have hj : j.val < 6 := j.2
    rcases (show j.val + (6 - j.val) % 6 = 0 ∨ j.val + (6 - j.val) % 6 = 6 by omega) with h0 | h6
    · rw [h0]; rfl
    · rw [h6]; exact planarRot60_iter_six_eq_id _

private lemma coe_highDualShellRotEquiv (j : Fin 6)
    (k : {k : {k : dualHexSubmodule // k ≠ 0} // k ∉ firstDualShellSub}) :
    ((highDualShellRotEquiv j k).1.1 : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanGeometry.planarRot60^[j.val]) (k.1.1 : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Explicit first-shell coercivity lower bound for `psiSum` in the large-`α` regime
(`α ≥ alphaBar`), with sharp coefficient `81 / 16` from `sum_firstDualShell_shellCosWeight_ge`:
`(81 / 16) * α² * r_*⁴ * (α - 2 / (π r_*²)) * exp (-π α r_*²) * ‖u‖² ≤
  psiSum α v u - psiSum α v 0`. -/
theorem psiSum_sub_zero_ge_firstDualShell {α : ℝ} (hα : alphaBar ≤ α)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ hexVoronoiCell) :
    (81 / 16) * α ^ 2 * rStar ^ 4 * (α - 2 / (Real.pi * rStar ^ 2)) *
        Real.exp (-Real.pi * α * rStar ^ 2) * ‖u‖ ^ 2 ≤
      psiSum α v u - psiSum α v 0 := by
  have hα_pos : 0 < α := lt_of_lt_of_le alphaBar_pos hα
  rw [psiSum_sub_zero_eq_poisson hα_pos hv u]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦
    (2 * Real.pi * α * ⟪k, v⟫_ℝ ^ 2 - 1) * gaussianFn α k *
      (1 - Real.cos (2 * Real.pi * ⟪u, k⟫_ℝ))
  change _ ≤ (α ^ 2 / (2 * Real.pi)) * ∑' k : {k : dualHexSubmodule // k ≠ 0}, F (k.1 : _)
  have hF_summ : Summable fun k : {k : dualHexSubmodule // k ≠ 0} ↦ F (k.1 : _) :=
    summable_psiSum_sub_zero_poisson_term hα_pos v u
  have hsplit := hF_summ.sum_add_tsum_subtype_compl firstDualShellSub
  have hsumA : ∑ k ∈ firstDualShellSub, F (k.1 : _) = ∑ s ∈ firstDualShell, F s :=
    sum_firstDualShellSub F
  have htail_nonneg : 0 ≤ ∑' k : {k : {k : dualHexSubmodule // k ≠ 0} // k ∉ firstDualShellSub},
      F (k.1.1 : _) := by
    let S := {k : {k : dualHexSubmodule // k ≠ 0} // k ∉ firstDualShellSub}
    have hS_summ : Summable fun k : S ↦ F (k.1.1 : _) :=
      hF_summ.comp_injective Subtype.val_injective
    have h6 : 6 * ∑' k : S, F (k.1.1 : _) =
        ∑' k : S, ∑ s ∈ regularHexagon (k.1.1 : EuclideanSpace ℝ (Fin 2)), F s := by
      have hconst : ∀ j : Fin 6,
          ∑' k : S, F ((highDualShellRotEquiv j k).1.1 : _) =
            ∑' k : S, F (k.1.1 : _) :=
        fun j ↦ (highDualShellRotEquiv j).tsum_eq (fun k : S ↦ F (k.1.1 : _))
      have hsum_j : 6 * ∑' k : S, F (k.1.1 : _) =
          ∑ j : Fin 6, ∑' k : S, F ((highDualShellRotEquiv j k).1.1 : _) := by
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      have hsumm_j : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
          Summable fun k : S ↦ F ((highDualShellRotEquiv j k).1.1 : _) :=
        fun j _ ↦ hS_summ.comp_injective (highDualShellRotEquiv j).injective
      rw [hsum_j, ← Summable.tsum_finsetSum hsumm_j]
      congr 1; ext k
      simp_rw [coe_highDualShellRotEquiv]
      exact (sum_regularHexagon (fun h0 ↦ k.1.2 (Subtype.ext h0)) F).symm
    have hnonneg6 : 0 ≤ 6 * ∑' k : S, F (k.1.1 : _) := by
      rw [h6]
      refine tsum_nonneg fun k ↦ ?_
      have hk_ne : (k.1.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ k.1.2 (Subtype.ext h0)
      refine le_trans ?_
        (sum_regularHexagon_poisson_term_ge hα_pos.le hv u (k.1.1 : EuclideanSpace ℝ (Fin 2)))
      have hnorm_ge : rStar ≤ ‖(k.1.1 : EuclideanSpace ℝ (Fin 2))‖ :=
        rStar_le_norm_of_mem_dualHexSubmodule k.1.1.2 hk_ne
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hrs_pos : 0 < rStar := rStar_pos
      have hinv_le : 2 / (Real.pi * ‖(k.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≤
          2 / (Real.pi * rStar ^ 2) := by gcongr
      have hdiff_pos : 0 ≤ α - 2 / (Real.pi * ‖(k.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
        linarith [two_div_pi_rStar_sq_lt_alphaBar, hα, hinv_le]
      have hgauss_nn : 0 ≤ gaussianFn α (k.1.1 : EuclideanSpace ℝ (Fin 2)) := by
        rw [gaussianFn_def]; positivity
      have hw_nn : 0 ≤ ∑ s ∈ regularHexagon (k.1.1 : EuclideanSpace ℝ (Fin 2)),
          shellCosWeight s u :=
        Finset.sum_nonneg fun s _ ↦ shellCosWeight_nonneg s u
      positivity
    linarith
  have hfirst_ge : (81 / 8) * Real.pi * rStar ^ 4 * (α - 2 / (Real.pi * rStar ^ 2)) *
      Real.exp (-Real.pi * α * rStar ^ 2) * ‖u‖ ^ 2 ≤ ∑ s ∈ firstDualShell, F s := by
    have hshell := sum_regularHexagon_poisson_term_ge hα_pos.le hv u (planarRot90 hexSigma)
    rw [← firstDualShell_def, planarRot90.norm_map, norm_hexSigma] at hshell
    have hgauss_eq : gaussianFn α (planarRot90 hexSigma) =
        Real.exp (-Real.pi * α * rStar ^ 2) := by
      rw [gaussianFn_def, planarRot90.norm_map, norm_hexSigma]
    rw [hgauss_eq] at hshell
    have hdiff_nn : 0 ≤ α - 2 / (Real.pi * rStar ^ 2) := by
      linarith [two_div_pi_rStar_sq_lt_alphaBar, hα]
    have hfac_nn : 0 ≤ (1 / 4) * Real.pi * rStar ^ 2 * (α - 2 / (Real.pi * rStar ^ 2)) *
        Real.exp (-Real.pi * α * rStar ^ 2) := by
      positivity [Real.pi_pos, rStar_pos]
    calc (81 / 8) * Real.pi * rStar ^ 4 * (α - 2 / (Real.pi * rStar ^ 2)) *
          Real.exp (-Real.pi * α * rStar ^ 2) * ‖u‖ ^ 2
        = (1 / 4) * Real.pi * rStar ^ 2 * (α - 2 / (Real.pi * rStar ^ 2)) *
            Real.exp (-Real.pi * α * rStar ^ 2) * ((81 / 2) * rStar ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ (1 / 4) * Real.pi * rStar ^ 2 * (α - 2 / (Real.pi * rStar ^ 2)) *
            Real.exp (-Real.pi * α * rStar ^ 2) *
            (∑ s ∈ firstDualShell, shellCosWeight s u) :=
          mul_le_mul_of_nonneg_left (sum_firstDualShell_shellCosWeight_ge hu) hfac_nn
      _ ≤ ∑ s ∈ firstDualShell, F s := hshell
  have htotal_ge : (81 / 8) * Real.pi * rStar ^ 4 * (α - 2 / (Real.pi * rStar ^ 2)) *
      Real.exp (-Real.pi * α * rStar ^ 2) * ‖u‖ ^ 2 ≤
      ∑' k : {k : dualHexSubmodule // k ≠ 0}, F (k.1 : _) := by
    rw [← hsplit, hsumA]; linarith
  have hpref_nn : 0 ≤ α ^ 2 / (2 * Real.pi) := by positivity [Real.pi_pos]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc (81 / 16) * α ^ 2 * rStar ^ 4 * (α - 2 / (Real.pi * rStar ^ 2)) *
        Real.exp (-Real.pi * α * rStar ^ 2) * ‖u‖ ^ 2
      = (α ^ 2 / (2 * Real.pi)) * ((81 / 8) * Real.pi * rStar ^ 4 *
          (α - 2 / (Real.pi * rStar ^ 2)) * Real.exp (-Real.pi * α * rStar ^ 2) * ‖u‖ ^ 2) := by
        field_simp [hpi]; ring
    _ ≤ (α ^ 2 / (2 * Real.pi)) * ∑' k : {k : dualHexSubmodule // k ≠ 0}, F (k.1 : _) :=
        mul_le_mul_of_nonneg_left htotal_ge hpref_nn

/-- Lemma C.1 (`210large`): for any upper cutoff `α_max`, there exists `c > 0` such that for all
`α ∈ [alphaBar, α_max]`, all unit vectors `v`, and all `u ∈ hexVoronoiCell`,
`c * ‖u‖² * exp (-(π / α) * r_*²) ≤ psiSum α v u - psiSum α v 0`. -/
theorem psiSum_sub_zero_ge_large_alpha (α_max : ℝ) :
    ∃ c > 0, ∀ α, alphaBar ≤ α → α ≤ α_max →
      ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
        ∀ u ∈ hexVoronoiCell,
          c * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
            psiSum α v u - psiSum α v 0 := by
  let c : ℝ := (81 / 16) * alphaBar ^ 2 * rStar ^ 4 *
    (alphaBar - 2 / (Real.pi * rStar ^ 2)) * Real.exp (-Real.pi * α_max * rStar ^ 2)
  have hgap : 0 < alphaBar - 2 / (Real.pi * rStar ^ 2) :=
    sub_pos.mpr two_div_pi_rStar_sq_lt_alphaBar
  have hc_pos : 0 < c := by dsimp [c]; positivity [alphaBar_pos, rStar_pos]
  refine ⟨c, hc_pos, fun α hα_lo hα_hi v hv u hu ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le alphaBar_pos hα_lo
  have hexp_le_one : Real.exp (-(Real.pi / α) * rStar ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hpos : 0 ≤ (Real.pi / α) * rStar ^ 2 := by positivity [Real.pi_pos]
    linarith
  have hα_sq : alphaBar ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ alphaBar_pos.le hα_lo 2
  have hgap_le : alphaBar - 2 / (Real.pi * rStar ^ 2) ≤ α - 2 / (Real.pi * rStar ^ 2) := by
    linarith
  have hdiff_nn : 0 ≤ α - 2 / (Real.pi * rStar ^ 2) := by linarith
  have hexp_mon :
      Real.exp (-Real.pi * α_max * rStar ^ 2) ≤ Real.exp (-Real.pi * α * rStar ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hpr : 0 ≤ Real.pi * rStar ^ 2 := by positivity [Real.pi_pos]
    nlinarith
  have hc_le : c ≤ (81 / 16) * α ^ 2 * rStar ^ 4 * (α - 2 / (Real.pi * rStar ^ 2)) *
      Real.exp (-Real.pi * α * rStar ^ 2) := by dsimp [c]; gcongr
  calc c * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2)
      ≤ c * ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp_le_one (by positivity)
    _ = c * ‖u‖ ^ 2 := mul_one _
    _ ≤ ((81 / 16) * α ^ 2 * rStar ^ 4 * (α - 2 / (Real.pi * rStar ^ 2)) *
          Real.exp (-Real.pi * α * rStar ^ 2)) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
    _ ≤ psiSum α v u - psiSum α v 0 := psiSum_sub_zero_ge_firstDualShell hα_lo hv hu

/-- Dual-lattice counterpart of Lemma C.1 (`210large`, Remark after Proposition 2.8): for any
upper cutoff `α_max`, there exists `c > 0` such that for all `α ∈ [alphaBar, α_max]`, all unit
vectors `v`, and all `ω ∈ dualVoronoiCell`,
`c * ‖ω‖² * exp (-(π / α) * r_*²) ≤ psiDualSum α v ω - psiDualSum α v 0`. -/
theorem psiDualSum_sub_zero_ge_large_alpha (α_max : ℝ) :
    ∃ c > 0, ∀ α, alphaBar ≤ α → α ≤ α_max →
      ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
        ∀ ω ∈ dualVoronoiCell,
          c * ‖ω‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
            psiDualSum α v ω - psiDualSum α v 0 := by
  obtain ⟨c, hc, hbound⟩ := psiSum_sub_zero_ge_large_alpha α_max
  refine ⟨c, hc, fun α hα_lo hα_hi v hv ω hω ↦ ?_⟩
  rw [psiDualSum_eq_psiSum, psiDualSum_eq_psiSum, map_zero]
  have hv' : ‖planarRot90.symm v‖ = 1 := by rw [planarRot90.symm.norm_map, hv]
  have hω' : planarRot90.symm ω ∈ hexVoronoiCell := mem_dualVoronoiCell_iff.mp hω
  have hres := hbound α hα_lo hα_hi (planarRot90.symm v) hv' (planarRot90.symm ω) hω'
  rwa [planarRot90.symm.norm_map] at hres

end LargeAlphaCoercivity

end Papers.arxiv_2511_03353
