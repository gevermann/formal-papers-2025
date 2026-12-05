module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.EntropyFirstDerivatives
public import Papers.arxiv_2508_21427.EntropyHessian
public import Papers.arxiv_2508_21427.FluxAndEntropy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Flux Jacobians and Entropy–Entropy Flux Compatibility

Formalization of Appendix A (`lines 1884–2006`) and `\eqref{entropy_flux_rel}` (`line 348`) of
Ferdinand Thein and Hendrik Ranocha, *Computing Radially-Symmetric Solutions of the
Ultra-Relativistic Euler Equations with Entropy-Stable Discontinuous Galerkin Methods*
(`arXiv:2508.21427`, `manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Entropy flux derivatives and flux Jacobian**: `hasDerivAt_physEntropyFluxPrim_pressure`,
  `deriv_physEntropyFluxPrim_pressure`, `hasFDerivAt_physEntropyFluxPrim_velocity`,
  `hasFDerivAt_physEntropyFlux`, `contDiffOn_physEntropyFlux`, `consFluxJacMatrix`,
  `hasFDerivAt_consFlux`, `contDiffOn_consFlux`, `fderiv_consFlux_eq`.
* **Entropy–flux compatibility and Lax convexity**:
  `physEntropyVars_vecMul_consFluxJacMatrix`, `fderiv_physEntropyFlux_eq_fderiv_consFlux`,
  `isSystemEntropyPairOn_consFlux_phys`, `isSystemEntropyPairOn_consFlux_math`,
  `isLaxConvexEntropyPairOn_consFlux`.
* **Appendix A compatibility-step witnesses (`lines 1992, 2001`)**:
  `paperLine1992_compatNum_ne_fderiv`, `paperLine2001_compatDenom_ne_fderiv`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex` (`arXiv:2508.21427`):
  - `lines 1884–1962` (`\eqref{deriv_etaflux_p}`, `\eqref{deriv_etaflux_u}`,
    `\eqref{deriv_etaflux_cons}`, `\eqref{eq:flux-normal-jac}`):
    `hasDerivAt_physEntropyFluxPrim_pressure`, `hasFDerivAt_physEntropyFluxPrim_velocity`,
    `hasFDerivAt_physEntropyFlux`, `consFluxJacMatrix`, `hasFDerivAt_consFlux`,
    `contDiffOn_consFlux`, `fderiv_consFlux_eq`.
  - `lines 346–350, 1964–2005` (`\eqref{entropy_flux_rel}`):
    `physEntropyVars_vecMul_consFluxJacMatrix`, `fderiv_physEntropyFlux_eq_fderiv_consFlux`,
    `isSystemEntropyPairOn_consFlux_phys`, `isSystemEntropyPairOn_consFlux_math`,
    `isLaxConvexEntropyPairOn_consFlux`.

## Formalization Notes

* `arXiv:2508.21427`, Appendix A (`lines 1992, 2001`): in the componentwise verification of
  `\eqref{entropy_flux_rel}`, `line 1992` writes `u_k² (1 + |u|²) - (3 + 2 |u|²)` instead of
  `u_k² (1 + 2 |u|²) - (3 + 2 |u|²)` (`paperLine1992_compatNum_ne_fderiv`), and `line 2001`
  writes `(1 + |u|²) (3 + 2 |u|²)` instead of `√(1 + |u|²) (3 + 2 |u|²)` in the denominator
  (`paperLine2001_compatDenom_ne_fderiv`; `\eqref{deriv_etaflux_cons}` on `lines 1901–1902` is
  exact).
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology

/-! ### Private Helpers -/

private noncomputable def coordProj (d : ℕ) (i : Fin (d + 1)) : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i

private lemma hasFDerivAt_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E} (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ (g y)⁻¹) (-((g x) ^ 2)⁻¹ • g') x :=
  (hasDerivAt_inv hg0).comp_hasFDerivAt x hg

private lemma hasFDerivAt_div_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hmul := hf.mul (hasFDerivAt_inv_comp hg hg0)
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (div_eq_mul_inv (f y) (g y)).symm)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma sum_ite_eq_sub_mul {d : ℕ} (k : Fin d) (c₁ c₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (v : Fin (d + 1) → ℝ) :
    (∑ m : Fin d, ((if m = k then c₁ else 0) - c₂ * u m) * v m.castSucc) =
      c₁ * v k.castSucc - c₂ * ∑ m : Fin d, u m * v m.castSucc := by
  have hsp : ∀ m : Fin d, ((if m = k then c₁ else 0) - c₂ * u m) * v m.castSucc =
      (if m = k then c₁ * v m.castSucc else 0) - c₂ * (u m * v m.castSucc) := fun m ↦ by
    split_ifs <;> ring
  simp only [hsp, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]

private lemma sum_consPressure_spatial {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (v : Fin (d + 1) → ℝ) :
    (∑ j : Fin d, (-2 * u j * lorentzFactor u / (3 + 2 * ‖u‖ ^ 2)) * v j.castSucc) =
      (-2 * lorentzFactor u / (3 + 2 * ‖u‖ ^ 2)) * ∑ b : Fin d, u b * v b.castSucc := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma energyComp_eq_prim {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    energyComp w = consPressure w * (3 + 4 * ‖consVelocity w‖ ^ 2) := by
  conv_lhs => rw [← primToCons_consPrim hw, energyComp_primToCons]

private lemma castSucc_eq_prim {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d)
    (j : Fin d) :
    w j.castSucc = 4 * consPressure w * consVelocity w j * lorentzFactor (consVelocity w) := by
  conv_lhs => rw [← primToCons_consPrim hw, primToCons_castSucc]

private lemma rpow_three_quarters_div {p : ℝ} (hp : 0 < p) :
    p ^ (3 / 4 : ℝ) / p = p ^ (-(1 / 4 : ℝ)) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp]; norm_num


private lemma alg_physEntropyFlux {p p14 Γ r uk S vk vL : ℝ}
    (hp : p ≠ 0) (hp14 : p14 ≠ 0) (hΓ : Γ ≠ 0) (hD : 3 + 2 * r ≠ 0) (hΓsq : Γ ^ 2 = 1 + r) :
    p * p14⁻¹ * ((4 * p * Γ)⁻¹ * vk + uk * (5 + 4 * r) / (4 * p * Γ * (3 + 2 * r)) * S -
        uk * (1 + r) / (p * (3 + 2 * r)) * vL) +
      uk * ((3 / 4 : ℝ) * p14⁻¹ * (-2 * Γ / (3 + 2 * r) * S +
        (1 + 2 * r) / (3 + 2 * r) * vL)) =
      (3 + 2 * r) / (4 * p14 * Γ * (3 + 2 * r)) * vk -
        uk * (1 + 2 * r) / (4 * p14 * Γ * (3 + 2 * r)) * S +
        -(uk * (1 - 2 * r)) / (4 * p14 * (3 + 2 * r)) * vL := by
  set D := 3 + 2 * r
  field_simp [hp, hp14, hΓ, hD]; dsimp [D]; ring_nf; simp only [hΓsq]; ring

private lemma alg_consFlux_eq {p Γ r ua S va vL : ℝ}
    (hp : p ≠ 0) (hΓ : Γ ≠ 0) (hD : 3 + 2 * r ≠ 0) (hΓsq : Γ ^ 2 = 1 + r) :
    (-2 * Γ / (3 + 2 * r) * S + (1 + 2 * r) / (3 + 2 * r) * vL) +
      ((p * (3 + 4 * r) + p)⁻¹ * (4 * p * ua * Γ * va + 4 * p * ua * Γ * va) -
        4 * p * ua * Γ * (4 * p * ua * Γ) / (p * (3 + 4 * r) + p) ^ 2 *
          (vL + (-2 * Γ / (3 + 2 * r) * S + (1 + 2 * r) / (3 + 2 * r) * vL))) =
      (-2 * Γ / (3 + 2 * r)) * S + ua / Γ * va + ua / Γ * va +
        2 * ua * ua / (Γ * (3 + 2 * r)) * S +
        ((1 + 2 * r) / (3 + 2 * r) - 4 * ua * ua / (3 + 2 * r)) * vL := by
  rw [show p * (3 + 4 * r) + p = 4 * p * Γ ^ 2 by rw [hΓsq]; ring]
  have hΓ3 : Γ ^ 3 = Γ * (1 + r) := by linear_combination Γ * hΓsq
  field_simp [hp, hΓ, hD]; ring_nf; simp only [hΓsq, hΓ3]; ring

private lemma alg_consFlux_ne {p Γ r ua uk S va vk vL : ℝ}
    (hp : p ≠ 0) (hΓ : Γ ≠ 0) (hD : 3 + 2 * r ≠ 0) (hΓsq : Γ ^ 2 = 1 + r) :
    (p * (3 + 4 * r) + p)⁻¹ * (4 * p * uk * Γ * va + 4 * p * ua * Γ * vk) -
      4 * p * ua * Γ * (4 * p * uk * Γ) / (p * (3 + 4 * r) + p) ^ 2 *
        (vL + (-2 * Γ / (3 + 2 * r) * S + (1 + 2 * r) / (3 + 2 * r) * vL)) =
      uk / Γ * va + ua / Γ * vk + 2 * uk * ua / (Γ * (3 + 2 * r)) * S +
        -(4 * uk * ua / (3 + 2 * r)) * vL := by
  rw [show p * (3 + 4 * r) + p = 4 * p * Γ ^ 2 by rw [hΓsq]; ring]
  field_simp [hp, hΓ, hD]; ring_nf; simp only [hΓsq]; ring

private lemma witness_u2_norm_sq :
    ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num

private lemma witness_u2_lorentzFactor :
    lorentzFactor (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) = Real.sqrt 5 := by
  rw [lorentzFactor_apply, witness_u2_norm_sq]; norm_num


/-! ### 1. Entropy Flux Derivatives, Flux Jacobian, and Entropy–Flux Compatibility -/

section FluxJacobianAndCompatibility

/-- Pressure derivative `\eqref{deriv_etaflux_p}` of `physEntropyFluxPrim` for `0 < p`. -/
theorem hasDerivAt_physEntropyFluxPrim_pressure {d : ℕ} (k : Fin d) {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun p' ↦ physEntropyFluxPrim k p' u)
      ((3 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u k) p := by
  exact (((((hasDerivAt_id p).rpow_const (p := (3 / 4 : ℝ)) (Or.inl hp.ne')).congr_deriv
    (by norm_num)).mul_const (u k)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p' ↦ (physEntropyFluxPrim_apply k p' u).symm))

/-- Derivative formula `\eqref{deriv_etaflux_p}`: `∂q_k/∂p = (3/4) q_k / p`. -/
theorem deriv_physEntropyFluxPrim_pressure {d : ℕ} (k : Fin d) {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    deriv (fun p' ↦ physEntropyFluxPrim k p' u) p =
      (3 / 4 : ℝ) * (physEntropyFluxPrim k p u / p) := by
  rw [(hasDerivAt_physEntropyFluxPrim_pressure k hp u).deriv, physEntropyFluxPrim_apply,
    show (3 / 4 : ℝ) * (p ^ (3 / 4 : ℝ) * u k / p) = (3 / 4 : ℝ) * (p ^ (3 / 4 : ℝ) / p) * u k by
      ring, rpow_three_quarters_div hp]

/-- Velocity Fréchet derivative `\eqref{deriv_etaflux_u}` of `physEntropyFluxPrim`. -/
theorem hasFDerivAt_physEntropyFluxPrim_velocity {d : ℕ} (k : Fin d) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u' ↦ physEntropyFluxPrim k p u')
      (p ^ (3 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) k) u := by
  rw [show (fun u' : EuclideanSpace ℝ (Fin d) ↦ physEntropyFluxPrim k p u') =
      fun u' ↦ (p ^ (3 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) k) u' from rfl]
  exact ContinuousLinearMap.hasFDerivAt _

/-- Conservative Fréchet derivative `\eqref{deriv_etaflux_cons}` of `physEntropyFlux k` on
`consAdmissibleSet d`. -/
theorem hasFDerivAt_physEntropyFlux {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    HasFDerivAt (physEntropyFlux k)
      (∑ j : Fin (d + 1),
        (Fin.lastCases
          (-(consVelocity w k * (1 - 2 * ‖consVelocity w‖ ^ 2)) /
            (4 * (consPressure w) ^ (1 / 4 : ℝ) * (3 + 2 * ‖consVelocity w‖ ^ 2)))
          (fun m ↦
            ((if m = k then 3 + 2 * ‖consVelocity w‖ ^ 2 else 0) -
              consVelocity w k * consVelocity w m * (1 + 2 * ‖consVelocity w‖ ^ 2)) /
              (4 * (consPressure w) ^ (1 / 4 : ℝ) * lorentzFactor (consVelocity w) *
                (3 + 2 * ‖consVelocity w‖ ^ 2)))
          j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j)
      w := by
  have hp := consPressure_pos_of_mem hw; have hΓ := lorentzFactor_pos (consVelocity w)
  have hD : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  have hp14 : consPressure w ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hp34_div :
      consPressure w ^ (3 / 4 : ℝ) = consPressure w * consPressure w ^ (-(1 / 4 : ℝ)) := by
    nth_rw 2 [← Real.rpow_one (consPressure w)]; rw [← Real.rpow_add hp]; norm_num
  have hcongr : physEntropyFlux k =ᶠ[𝓝 w]
      (fun w' ↦ (consPressure w') ^ (3 / 4 : ℝ)) * (fun w' ↦ consVelocity w' k) :=
    Filter.Eventually.of_forall fun w' ↦ by
      change physEntropyFlux k w' = (consPressure w') ^ (3 / 4 : ℝ) * consVelocity w' k
      rw [physEntropyFlux_apply, physEntropyFluxPrim_apply]
  have hprod := ((hasFDerivAt_consPressure_rpow hw (3 / 4 : ℝ)).mul
    (hasFDerivAt_consVelocity_coord hw k)).congr_of_eventuallyEq hcongr
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [Fin.sum_univ_castSucc, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [fderiv_consVelocity_coord_prim hw k v, fderiv_consPressure_apply_prim hw v,
    show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num, hp34_div, Real.rpow_neg hp.le (1 / 4 : ℝ),
    sum_consPressure_spatial]
  rw [show (∑ m : Fin d, ((if m = k then 3 + 2 * ‖consVelocity w‖ ^ 2 else 0) -
        consVelocity w k * consVelocity w m * (1 + 2 * ‖consVelocity w‖ ^ 2)) /
        (4 * consPressure w ^ (1 / 4 : ℝ) * lorentzFactor (consVelocity w) *
          (3 + 2 * ‖consVelocity w‖ ^ 2)) * v m.castSucc) =
      ∑ m : Fin d, ((if m = k then (3 + 2 * ‖consVelocity w‖ ^ 2) /
        (4 * consPressure w ^ (1 / 4 : ℝ) * lorentzFactor (consVelocity w) *
          (3 + 2 * ‖consVelocity w‖ ^ 2)) else 0) -
        (consVelocity w k * (1 + 2 * ‖consVelocity w‖ ^ 2) / (4 * consPressure w ^ (1 / 4 : ℝ) *
          lorentzFactor (consVelocity w) * (3 + 2 * ‖consVelocity w‖ ^ 2))) *
          consVelocity w m) * v m.castSucc from
    Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring]
  rw [sum_ite_eq_sub_mul]
  exact alg_physEntropyFlux hp.ne' hp14 hΓ.ne' hD (lorentzFactor_sq (consVelocity w))

/-- Smoothness (`C²`) of `physEntropyFlux k` on `consAdmissibleSet d`. -/
theorem contDiffOn_physEntropyFlux {d : ℕ} (k : Fin d) :
    ContDiffOn ℝ 2 (physEntropyFlux k) (consAdmissibleSet d) :=
  ((((coordProj d k.castSucc).contDiff.contDiffOn.mul
    (contDiffOn_consPressure.rpow_const_of_ne fun _ hw ↦ (consPressure_pos_of_mem hw).ne')).div
    (contDiffOn_const.mul (((coordProj d (Fin.last d)).contDiff.contDiffOn.add
      contDiffOn_consPressure).sqrt fun _ hw ↦ (energyComp_add_consPressure_pos_of_mem hw).ne'))
    fun _ hw ↦ mul_ne_zero two_ne_zero
      (Real.sqrt_pos.mpr (energyComp_add_consPressure_pos_of_mem hw)).ne')).congr
    fun _ hw ↦ physEntropyFlux_eq_div_sqrt k hw

/-- Normal flux Jacobian matrix `\eqref{eq:flux-normal-jac}` of `consFlux k` in primitive velocity
variables `u`: block form `[Ā, ā; e_k^T, 0]`. -/
noncomputable def consFluxJacMatrix {d : ℕ} (k : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j : Fin (d + 1) ↦
    Fin.lastCases (Fin.lastCases (0 : ℝ) (fun b ↦ if b = k then 1 else 0) j)
      (fun a ↦ Fin.lastCases ((if a = k then (1 + 2 * ‖u‖ ^ 2) / (3 + 2 * ‖u‖ ^ 2) else 0) -
          4 * u k * u a / (3 + 2 * ‖u‖ ^ 2))
        (fun b ↦ -2 * (lorentzFactor u / (3 + 2 * ‖u‖ ^ 2)) * (if a = k then u b else 0) +
          (if a = b then u k / lorentzFactor u else 0) +
          (if b = k then u a / lorentzFactor u else 0) +
          2 * u k * u a * u b / (lorentzFactor u * (3 + 2 * ‖u‖ ^ 2))) j) i

theorem consFluxJacMatrix_apply {d : ℕ} (k : Fin d) (u : EuclideanSpace ℝ (Fin d))
    (i j : Fin (d + 1)) :
    consFluxJacMatrix k u i j =
      Fin.lastCases (Fin.lastCases (0 : ℝ) (fun b ↦ if b = k then 1 else 0) j)
        (fun a ↦ Fin.lastCases ((if a = k then (1 + 2 * ‖u‖ ^ 2) / (3 + 2 * ‖u‖ ^ 2) else 0) -
            4 * u k * u a / (3 + 2 * ‖u‖ ^ 2))
          (fun b ↦ -2 * (lorentzFactor u / (3 + 2 * ‖u‖ ^ 2)) * (if a = k then u b else 0) +
            (if a = b then u k / lorentzFactor u else 0) +
            (if b = k then u a / lorentzFactor u else 0) +
            2 * u k * u a * u b / (lorentzFactor u * (3 + 2 * ‖u‖ ^ 2))) j) i := rfl

private lemma consFluxJacMatrix_spatial_sum {d : ℕ} (k a : Fin d) (u : EuclideanSpace ℝ (Fin d))
    (v : Fin (d + 1) → ℝ) :
    (∑ b : Fin d, consFluxJacMatrix k u a.castSucc b.castSucc * v b.castSucc) =
      (if a = k then (-2 * lorentzFactor u / (3 + 2 * ‖u‖ ^ 2)) *
        ∑ b : Fin d, u b * v b.castSucc else 0) +
      (u k / lorentzFactor u) * v a.castSucc + (u a / lorentzFactor u) * v k.castSucc +
      (2 * u k * u a / (lorentzFactor u * (3 + 2 * ‖u‖ ^ 2))) *
        ∑ b : Fin d, u b * v b.castSucc := by
  have hsp : ∀ b : Fin d, consFluxJacMatrix k u a.castSucc b.castSucc * v b.castSucc =
      (if a = k then (-2 * lorentzFactor u / (3 + 2 * ‖u‖ ^ 2)) * (u b * v b.castSucc) else 0) +
      (if b = a then (u k / lorentzFactor u) * v b.castSucc else 0) +
      (if b = k then (u a / lorentzFactor u) * v b.castSucc else 0) +
      (2 * u k * u a / (lorentzFactor u * (3 + 2 * ‖u‖ ^ 2))) * (u b * v b.castSucc) := fun b ↦ by
    simp only [consFluxJacMatrix_apply, Fin.lastCases_castSucc]
    by_cases h1 : a = k <;> by_cases h2 : a = b <;> by_cases h3 : b = k
    all_goals simp [h1, h2, h3, Ne.symm]; ring
  simp only [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with hak <;> simp only [Finset.sum_const_zero, zero_add, ← Finset.mul_sum]

/-- Fréchet differentiability of `consFlux k` on `consAdmissibleSet d` with Jacobian
`consFluxJacMatrix k (consVelocity w)`. -/
theorem hasFDerivAt_consFlux {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    HasFDerivAt (consFlux k)
      (consFluxJacMatrix k (consVelocity w)).mulVecLin.toContinuousLinearMap w := by
  have hp := consPressure_pos_of_mem hw; have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hΓ := lorentzFactor_pos (consVelocity w)
  have hD : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  have hE := energyComp_eq_prim hw
  have hp_f' : HasFDerivAt (consPressure (d := d)) (fderiv ℝ (consPressure (d := d)) w) w :=
    (hasFDerivAt_consPressure hw).differentiableAt.hasFDerivAt
  have hE_f : HasFDerivAt (energyComp (d := d)) (coordProj d (Fin.last d)) w :=
    (coordProj d (Fin.last d)).hasFDerivAt
  have hpi : HasFDerivAt (consFlux k) (ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin (d + 1), consFluxJacMatrix k (consVelocity w) i j • coordProj d j) w := by
    refine hasFDerivAt_pi.mpr fun i ↦ Fin.lastCases ?_ (fun a ↦ ?_) i
    · rw [show (fun w' ↦ consFlux k w' (Fin.last d)) = fun w' ↦ w' k.castSucc from
        funext fun w' ↦ consFlux_last k w']
      refine (coordProj d k.castSucc).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [Fin.sum_univ_castSucc, coordProj, consFluxJacMatrix_apply]
    · have hnum : HasFDerivAt (fun w' ↦ w' a.castSucc * w' k.castSucc)
          (w k.castSucc • coordProj d a.castSucc + w a.castSucc • coordProj d k.castSucc) w := by
        refine ((coordProj d a.castSucc).hasFDerivAt.mul
          (coordProj d k.castSucc).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [coordProj]; ring
      have hdiv := hasFDerivAt_div_comp hnum (hE_f.fun_add hp_f') hEp.ne'
      by_cases hak : a = k
      · subst hak
        have hcongr : (fun w' ↦ consFlux a w' a.castSucc) =ᶠ[𝓝 w] consPressure +
            fun w' ↦ w' a.castSucc * w' a.castSucc / (energyComp w' + consPressure w') :=
          Filter.Eventually.of_forall fun w' ↦ by
            change consFlux a w' a.castSucc = _
            rw [consFlux_castSucc]; simp
        refine ((hp_f'.add hdiv).congr_of_eventuallyEq hcongr).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [Fin.sum_univ_castSucc, add_apply, sub_apply, smul_apply, sum_apply, coordProj,
          ContinuousLinearMap.proj_apply, smul_eq_mul, mul_add]
        conv_rhs => arg 2; rw [consFluxJacMatrix_apply]; simp only [Fin.lastCases_castSucc,
          Fin.lastCases_last, ↓reduceIte]
        rw [fderiv_consPressure_apply_prim hw v, castSucc_eq_prim hw a, hE,
          consFluxJacMatrix_spatial_sum]
        simp only [↓reduceIte]
        rw [sum_consPressure_spatial]
        have halg := alg_consFlux_eq (p := consPressure w) (Γ := lorentzFactor (consVelocity w))
          (r := ‖consVelocity w‖ ^ 2) (ua := consVelocity w a)
          (S := ∑ b : Fin d, consVelocity w b * v b.castSucc) (va := v a.castSucc)
          (vL := v (Fin.last d)) hp.ne' hΓ.ne' hD (lorentzFactor_sq (consVelocity w))
        linear_combination halg
      · have hcongr : (fun w' ↦ consFlux k w' a.castSucc) =ᶠ[𝓝 w] (fun _ ↦ (0 : ℝ)) +
            fun w' ↦ w' a.castSucc * w' k.castSucc / (energyComp w' + consPressure w') :=
          Filter.Eventually.of_forall fun w' ↦ by
            change consFlux k w' a.castSucc = _
            rw [consFlux_castSucc]; simp [hak]
        refine (((hasFDerivAt_const (0 : ℝ) w).add hdiv).congr_of_eventuallyEq hcongr).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [Fin.sum_univ_castSucc, add_apply, sub_apply, smul_apply, sum_apply, coordProj,
          ContinuousLinearMap.proj_apply, smul_eq_mul, zero_add, mul_add]
        conv_rhs => arg 2; rw [consFluxJacMatrix_apply]; simp only [Fin.lastCases_castSucc,
          Fin.lastCases_last, hak, ↓reduceIte, zero_sub]
        rw [fderiv_consPressure_apply_prim hw v, castSucc_eq_prim hw a, castSucc_eq_prim hw k,
          hE, consFluxJacMatrix_spatial_sum]
        simp only [hak, ↓reduceIte, zero_add]
        rw [sum_consPressure_spatial]
        have halg := alg_consFlux_ne (p := consPressure w) (Γ := lorentzFactor (consVelocity w))
          (r := ‖consVelocity w‖ ^ 2) (ua := consVelocity w a) (uk := consVelocity w k)
          (S := ∑ b : Fin d, consVelocity w b * v b.castSucc) (va := v a.castSucc)
          (vk := v k.castSucc) (vL := v (Fin.last d)) hp.ne' hΓ.ne' hD
          (lorentzFactor_sq (consVelocity w))
        linear_combination halg
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; simp [Matrix.mulVec, dotProduct, coordProj]

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`) of `consFlux k` on `consAdmissibleSet d`. -/
theorem contDiffOn_consFlux {d : ℕ} {n : WithTop ℕ∞} (k : Fin d) :
    ContDiffOn ℝ n (consFlux k) (consAdmissibleSet d) := by
  rw [contDiffOn_pi]; refine Fin.lastCases ?_ (fun a ↦ ?_)
  · rw [show (fun w ↦ consFlux k w (Fin.last d)) = fun w ↦ w k.castSucc from
      funext fun w ↦ consFlux_last k w]
    exact (coordProj d k.castSucc).contDiff.contDiffOn
  · rw [show (fun w ↦ consFlux k w a.castSucc) = fun w ↦ (if a = k then consPressure w else 0) +
        w a.castSucc * w k.castSucc / (energyComp w + consPressure w) from
      funext fun w ↦ consFlux_castSucc k w a]
    have hpres : ContDiffOn ℝ n (fun w ↦ if a = k then consPressure w else (0 : ℝ))
        (consAdmissibleSet d) := by
      split_ifs; exacts [contDiffOn_consPressure, contDiffOn_const]
    exact hpres.add (((coordProj d a.castSucc).contDiff.contDiffOn.mul
      (coordProj d k.castSucc).contDiff.contDiffOn).div
      ((coordProj d (Fin.last d)).contDiff.contDiffOn.add contDiffOn_consPressure)
      fun _ hw ↦ (energyComp_add_consPressure_pos_of_mem hw).ne')

/-- Matrix–vector formula for `fderiv ℝ (consFlux k) w v` on `consAdmissibleSet d`. -/
theorem fderiv_consFlux_eq {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (v : Fin (d + 1) → ℝ) :
    fderiv ℝ (consFlux k) w v = consFluxJacMatrix k (consVelocity w) *ᵥ v := by
  rw [(hasFDerivAt_consFlux k hw).fderiv]; rfl

/-- Componentwise entropy–flux compatibility `\eqref{entropy_flux_rel}` in vector–matrix form:
`physEntropyVars w ᵥ* consFluxJacMatrix k (consVelocity w) = ∇_w q_k(w)`. -/
theorem physEntropyVars_vecMul_consFluxJacMatrix {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (j : Fin (d + 1)) :
    (physEntropyVars w ᵥ* consFluxJacMatrix k (consVelocity w)) j =
      fderiv ℝ (physEntropyFlux k) w (Pi.single j 1) := by
  have hp := consPressure_pos_of_mem hw; have hΓ := lorentzFactor_pos (consVelocity w)
  have hΓsq := lorentzFactor_sq (consVelocity w)
  have hD : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  have hp14 : consPressure w ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  rw [(hasFDerivAt_physEntropyFlux k hw).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]
  simp only [physEntropyVars_apply, physEntropyVarsPrim_castSucc_eq hp,
    physEntropyVarsPrim_last_eq hp, consFluxJacMatrix_apply, Real.rpow_neg hp.le (1 / 4 : ℝ)]
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
    rw [show (∑ m : Fin d, -(1 / 4 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ * consVelocity w m *
        ((if m = k then (1 + 2 * ‖consVelocity w‖ ^ 2) / (3 + 2 * ‖consVelocity w‖ ^ 2) else 0) -
          4 * consVelocity w k * consVelocity w m / (3 + 2 * ‖consVelocity w‖ ^ 2))) =
        ∑ m : Fin d, ((if m = k then -(1 / 4 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ *
          consVelocity w m * ((1 + 2 * ‖consVelocity w‖ ^ 2) / (3 + 2 * ‖consVelocity w‖ ^ 2))
        else 0) + ((consPressure w ^ (1 / 4 : ℝ))⁻¹ * consVelocity w k /
          (3 + 2 * ‖consVelocity w‖ ^ 2)) * consVelocity w m ^ 2) from
      Finset.sum_congr rfl fun m _ ↦ by split_ifs with hmk <;> [subst hmk; skip] <;> ring]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    set D := 3 + 2 * ‖consVelocity w‖ ^ 2; field_simp [hp14, hD]; ring
  · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    have hsp : ∀ m : Fin d, -(1 / 4 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ * consVelocity w m *
        (-2 * (lorentzFactor (consVelocity w) / (3 + 2 * ‖consVelocity w‖ ^ 2)) *
          (if m = k then consVelocity w i else 0) +
          (if m = i then consVelocity w k / lorentzFactor (consVelocity w) else 0) +
          (if i = k then consVelocity w m / lorentzFactor (consVelocity w) else 0) +
          2 * consVelocity w k * consVelocity w m * consVelocity w i /
            (lorentzFactor (consVelocity w) * (3 + 2 * ‖consVelocity w‖ ^ 2))) =
        (if m = k then (1 / 2 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ * consVelocity w m *
          consVelocity w i * lorentzFactor (consVelocity w) / (3 + 2 * ‖consVelocity w‖ ^ 2)
        else 0) -
        (if m = i then (1 / 4 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ * consVelocity w m *
          consVelocity w k / lorentzFactor (consVelocity w) else 0) -
        (if i = k then (1 / 4 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ *
          (consVelocity w m) ^ 2 / lorentzFactor (consVelocity w) else 0) -
        ((1 / 2 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ * consVelocity w k * consVelocity w i /
          (lorentzFactor (consVelocity w) * (3 + 2 * ‖consVelocity w‖ ^ 2))) *
          (consVelocity w m) ^ 2 := fun m ↦ by split_ifs <;> ring
    simp only [hsp, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show (∑ m : Fin d, if i = k then (1 / 4 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ *
        consVelocity w m ^ 2 / lorentzFactor (consVelocity w) else 0) =
        if i = k then (1 / 4 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ *
          ‖consVelocity w‖ ^ 2 / lorentzFactor (consVelocity w) else 0 by
      split_ifs; · rw [← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      · simp]
    rw [show (∑ m : Fin d, ((1 / 2 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ *
        consVelocity w k * consVelocity w i / (lorentzFactor (consVelocity w) *
          (3 + 2 * ‖consVelocity w‖ ^ 2))) * consVelocity w m ^ 2) =
        (1 / 2 : ℝ) * (consPressure w ^ (1 / 4 : ℝ))⁻¹ * consVelocity w k * consVelocity w i *
          ‖consVelocity w‖ ^ 2 / (lorentzFactor (consVelocity w) *
            (3 + 2 * ‖consVelocity w‖ ^ 2)) by
      rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]; ring]
    set D := 3 + 2 * ‖consVelocity w‖ ^ 2
    split_ifs with hik
    · subst hik; field_simp [hp14, hΓ.ne', hD]
      linear_combination (4 * consVelocity w i ^ 2 + 6 + 4 * ‖consVelocity w‖ ^ 2) * hΓsq
    · field_simp [hp14, hΓ.ne', hD]
      linear_combination (4 * consVelocity w k * consVelocity w i) * hΓsq

/-- Coordinate-free entropy–entropy flux compatibility `\eqref{entropy_flux_rel}` on
`consAdmissibleSet d`: `Dq_k(w)(v) = Dη(w)(DF_k(w)(v))`. -/
theorem fderiv_physEntropyFlux_eq_fderiv_consFlux {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (v : Fin (d + 1) → ℝ) :
    fderiv ℝ (physEntropyFlux k) w v =
      fderiv ℝ (physEntropy (d := d)) w (fderiv ℝ (consFlux k) w v) := by
  have h1 : fderiv ℝ (physEntropyFlux k) w v =
      ∑ j : Fin (d + 1), fderiv ℝ (physEntropyFlux k) w (Pi.single j 1) * v j := by
    have hv : v = ∑ j : Fin (d + 1), v j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [h1, fderiv_physEntropy hw, fderiv_consFlux_eq k hw v, Matrix.dotProduct_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [physEntropyVars_vecMul_consFluxJacMatrix k hw j]

/-- Entropy–flux compatibility `\eqref{entropy_flux_rel}` for physical pair `(η, q_k)`. -/
theorem isSystemEntropyPairOn_consFlux_phys {d : ℕ} (k : Fin d) :
    MeasureTheory.IsSystemEntropyPairOn (consAdmissibleSet d) (consFlux k)
      (physEntropy (d := d)) (physEntropyFlux k) := fun _ hw ↦
  ⟨(hasFDerivAt_consFlux k hw).differentiableAt, (hasFDerivAt_physEntropy hw).differentiableAt,
    (hasFDerivAt_physEntropyFlux k hw).differentiableAt,
    fderiv_physEntropyFlux_eq_fderiv_consFlux k hw⟩

/-- Entropy–flux compatibility `\eqref{entropy_flux_rel}` for math pair `(-η, -q_k)`. -/
theorem isSystemEntropyPairOn_consFlux_math {d : ℕ} (k : Fin d) :
    MeasureTheory.IsSystemEntropyPairOn (consAdmissibleSet d) (consFlux k)
      (mathEntropy (d := d)) (mathEntropyFlux k) := fun w hw ↦ by
  have hphys := isSystemEntropyPairOn_consFlux_phys k w hw
  have hq : (mathEntropyFlux k) = -physEntropyFlux k := mathEntropyFlux_def k
  have hη : (mathEntropy (d := d)) = -physEntropy := mathEntropy_def
  refine ⟨hphys.1, hη ▸ hphys.2.1.neg, hq ▸ hphys.2.2.1.neg, fun v ↦ ?_⟩
  rw [hq, hη, fderiv_neg, fderiv_neg, neg_apply, neg_apply, hphys.2.2.2 v]

/-- Mathematical entropy pair `(mathEntropy, mathEntropyFlux k)` is a convex `C²` Lax pair. -/
theorem isLaxConvexEntropyPairOn_consFlux {d : ℕ} (k : Fin d) :
    MeasureTheory.IsLaxConvexEntropyPairOn (consAdmissibleSet d) (consFlux k)
      (mathEntropy (d := d)) (mathEntropyFlux k) :=
  ⟨isOpen_consAdmissibleSet d, contDiffOn_mathEntropy,
    (mathEntropyFlux_def k).symm ▸ (contDiffOn_physEntropyFlux k).neg,
    isSystemEntropyPairOn_consFlux_math k, fun _ hw v ↦ by
      by_cases hv : v = 0; · subst hv; simp
      · exact (fderiv_fderiv_mathEntropy_pos hw hv).le⟩

/-- Discrepancy at `d = 2, p = 1, u = (2, 0), k = 0` between `∂_{w₀} q₀` and line 1992. -/
theorem paperLine1992_compatNum_ne_fderiv :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    fderiv ℝ (physEntropyFlux (0 : Fin 2)) (primToCons 1 u₀) (Pi.single 0 1) ≠
      -(1 / 4 : ℝ) * (physEntropyPrim 1 u₀ / 1) * ((u₀ 0 ^ 2 * (1 + ‖u₀‖ ^ 2) -
        (3 + 2 * ‖u₀‖ ^ 2)) / ((1 + ‖u₀‖ ^ 2) * (3 + 2 * ‖u₀‖ ^ 2))) := by
  intro u₀; have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl; have hu0 : u₀ 0 = 2 := rfl
  have hnorm : ‖u₀‖ ^ 2 = 4 := witness_u2_norm_sq
  have hlz : lorentzFactor u₀ = Real.sqrt 5 := witness_u2_lorentzFactor
  rw [(hasFDerivAt_physEntropyFlux 0 (primToCons_mem_consAdmissibleSet one_pos u₀)).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (0 : Fin 3) (fun b _ hbk ↦ by simp [hbk]) (by simp), h0]
  simp only [↓reduceIte, mul_one, Fin.lastCases_castSucc, consPressure_primToCons one_pos u₀,
    consVelocity_primToCons one_pos u₀, physEntropyPrim_apply, hnorm, hlz, Real.one_rpow, hu0]
  intro heq; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'] at heq
  norm_num at heq

/-- Discrepancy at `d = 2, p = 1, u = (2, 0), k = 0` between `∂_{w₂} q₀` and the intermediate
denominator expression `(1 + |u|²) (3 + 2 |u|²)` on `line 2001`. -/
theorem paperLine2001_compatDenom_ne_fderiv :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    fderiv ℝ (physEntropyFlux (0 : Fin 2)) (primToCons 1 u₀) (Pi.single (Fin.last 2) 1) ≠
      -(1 / 4 : ℝ) * (physEntropyPrim 1 u₀ / 1) * ((u₀ 0 * (1 - 2 * ‖u₀‖ ^ 2)) /
        ((1 + ‖u₀‖ ^ 2) * (3 + 2 * ‖u₀‖ ^ 2))) := by
  intro u₀; have hu0 : u₀ 0 = 2 := rfl
  have hnorm : ‖u₀‖ ^ 2 = 4 := witness_u2_norm_sq
  have hlz : lorentzFactor u₀ = Real.sqrt 5 := witness_u2_lorentzFactor
  rw [(hasFDerivAt_physEntropyFlux 0 (primToCons_mem_consAdmissibleSet one_pos u₀)).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.last 2)
    (fun b _ hbk ↦ by simp only [hbk, ↓reduceIte, mul_zero]) (by simp)]
  simp only [↓reduceIte, mul_one, Fin.lastCases_last, consPressure_primToCons one_pos u₀,
    consVelocity_primToCons one_pos u₀, physEntropyPrim_apply, hnorm, hlz, Real.one_rpow, hu0]
  have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  intro heq; field_simp [hs5] at heq
  have h5 : Real.sqrt 5 = 5 := by linarith
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h5] at hsq; norm_num at hsq

end FluxJacobianAndCompatibility

end Papers.arxiv_2508_21427
