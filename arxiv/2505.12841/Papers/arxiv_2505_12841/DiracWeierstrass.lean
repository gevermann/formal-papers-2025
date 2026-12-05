module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, Iskander A. Taimanov, "The
   Ozawa solution to the Davey--Stewartson II equations and surface theory", arXiv:2505.12841
   (v1), https://arxiv.org/abs/2505.12841v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# 2D Dirac Operators, Pseudo-Conformal Covariance, DSII, and Weierstrass Representation

This module formalizes the differential-geometric and integrable-systems framework of Sections 1
and 2 of Huang and Taimanov (`arXiv:2505.12841v1`), stated on the canonical planar Wirtinger
operators `Complex.planarWirtingerDeriv` and `Complex.planarWirtingerDerivBar`, `Matrix (Fin 2)
(Fin 2) ℂ`, and `EuclideanSpace ℝ (Fin 4)`:

* Two-dimensional Dirac operators `\mathcal{D}` and `\mathcal{D}^\vee` with complex potential
  `U : ℂ → ℂ` and their pseudo-conformal covariance.
* The Davey--Stewartson II (DSII) system.
* The quaternionic `2 × 2` matrix identification of `ℝ⁴` (`EuclideanSpace ℝ (Fin 4)`), the
  Weierstrass spinor surface `1`-form `\Omega(\Phi, \Psi)`, its integrability (closure) for
  `C²` Dirac spinors, its reduction to `ℝ³` (`x⁴ = 0`) when `\Phi = \Psi`, and its
  pseudo-conformal scaling law.

## Main declarations

* `Papers.arxiv_2505_12841.IsDiracSol`, `Papers.arxiv_2505_12841.IsDualDiracSol`: Dirac and
  dual Dirac equations `\mathcal{D}\Psi = 0` and `\mathcal{D}^\vee \Phi = 0`.
* `Papers.arxiv_2505_12841.pseudoConformalPotentialPhase`,
  `Papers.arxiv_2505_12841.pseudoConformal_isDiracSol_phase`,
  `Papers.arxiv_2505_12841.pseudoConformal_isDualDiracSol_phase`: pseudo-conformal covariance of
  the 2D Dirac system for arbitrary real phase parameter `\alpha` (specializing to `\alpha = -1/8`
  in Section 2 and `\alpha = 1/4` for DSII).
* `Papers.arxiv_2505_12841.IsDSIISolution`: the Davey--Stewartson II system.
* `Papers.arxiv_2505_12841.quatMat`, `Papers.arxiv_2505_12841.weierstrassDz`,
  `Papers.arxiv_2505_12841.weierstrassDbar`, `Papers.arxiv_2505_12841.IsWeierstrassSurface`,
  `Papers.arxiv_2505_12841.weierstrassForm_closed`,
  `Papers.arxiv_2505_12841.isWeierstrassSurface_pseudoConformal`: Weierstrass representation of
  surfaces in `ℝ⁴` and `ℝ³`.

## Source correspondence

* Equation `\label{dsii}` (Section 1): `IsDSIISolution`.
* Equation `\label{diracc}` (Section 1) and Section 2 Dirac system: `IsDiracSol`,
  `IsDualDiracSol`, `IsDiracSol.quaternionicPartner`.
* Equation `\label{weier}` (Section 1): `quatMat`, `weierstrassDz`, `weierstrassDbar`,
  `IsWeierstrassSurface`, `isWeierstrassSurface_iff_fderiv`, `weierstrassForm_closed`,
  `weierstrass_trace_eq_zero_of_selfDual`.
* Section 2 first observation (pseudo-conformal spinor transformation):
  `pseudoConformalPotential`, `pseudoConformalPsi₁`, `pseudoConformalPsi₂`,
  `pseudoConformalPhi₁`, `pseudoConformalPhi₂`, `pseudoConformal_isDiracSol`,
  `pseudoConformal_isDualDiracSol`, `isWeierstrassSurface_pseudoConformal`.

## Formalization Notes

* In Equation `\label{dsii}` combined with the pseudo-conformal ansatz in Section 2, using
  `\partial = \frac{1}{2}(\partial_x - i\partial_y)` requires the phase factor
  `\exp(i(z^2 + \bar{z}^2)/(4t))` (`\alpha = 1/4`) rather than `\exp(-i(z^2 + \bar{z}^2)/(8t))`
  (`\alpha = -1/8`) so that the transformed potential satisfies Equation `\label{dsii}`
  verbatim; see `Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Complex ComplexConjugate Matrix TauCeti

namespace Papers.arxiv_2505_12841

/-! ### Planar Wirtinger calculus helpers -/

/-- Linearity of `Complex.planarWirtingerDeriv` with respect to subtraction. -/
theorem planarWirtingerDeriv_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ f w - g w) z =
      planarWirtingerDeriv f z - planarWirtingerDeriv g z := by
  change wirtingerDeriv (f - g) z 1 = wirtingerDeriv f z 1 - wirtingerDeriv g z 1
  rw [wirtingerDeriv_sub hf hg]
  rfl

/-- Linearity of `Complex.planarWirtingerDerivBar` with respect to subtraction. -/
theorem planarWirtingerDerivBar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ f w - g w) z =
      planarWirtingerDerivBar f z - planarWirtingerDerivBar g z := by
  change conjWirtingerDeriv (f - g) z 1 = conjWirtingerDeriv f z 1 - conjWirtingerDeriv g z 1
  rw [conjWirtingerDeriv_sub hf hg]
  rfl

/-- Constant complex scalar multiplication commutes with `Complex.planarWirtingerDeriv`. -/
theorem planarWirtingerDeriv_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv]
  have h : (fun w ↦ c * f w) = c • f := rfl
  rw [h, fderiv_const_smul_field c]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Constant complex scalar multiplication commutes with `Complex.planarWirtingerDerivBar`. -/
theorem planarWirtingerDerivBar_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ c * f w) z = c * planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  have h : (fun w ↦ c * f w) = c • f := rfl
  rw [h, fderiv_const_smul_field c]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Product rule for `Complex.planarWirtingerDeriv`. -/
theorem planarWirtingerDeriv_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ f w * g w) z =
      f z * planarWirtingerDeriv g z + planarWirtingerDeriv f z * g z := by
  rw [planarWirtingerDeriv_apply]
  simpa [planarWirtingerDeriv_apply, smul_eq_mul] using wirtingerDeriv_smul_apply hf hg 1

/-- Product rule for `Complex.planarWirtingerDerivBar`. -/
theorem planarWirtingerDerivBar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ f w * g w) z =
      f z * planarWirtingerDerivBar g z + planarWirtingerDerivBar f z * g z := by
  rw [planarWirtingerDerivBar_apply]
  simpa [planarWirtingerDerivBar_apply, smul_eq_mul] using conjWirtingerDeriv_smul_apply hf hg 1

/-- Complex conjugation swaps `planarWirtingerDeriv` and `planarWirtingerDerivBar`. -/
theorem planarWirtingerDeriv_conj_fun (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ conj (f w)) z = conj (planarWirtingerDerivBar f z) := by
  have h : (fun w ↦ conj (f w)) = conjCLE ∘ f := rfl
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, h,
    conjCLE.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, map_mul, map_add, map_inv₀, map_ofNat, conj_I]
  have h1 : (conjCLE : ℂ →L[ℝ] ℂ) (fderiv ℝ f z 1) = conj (fderiv ℝ f z 1) := rfl
  have h2 : (conjCLE : ℂ →L[ℝ] ℂ) (fderiv ℝ f z I) = conj (fderiv ℝ f z I) := rfl
  rw [h1, h2]
  ring

/-- Complex conjugation swaps `planarWirtingerDerivBar` and `planarWirtingerDeriv`. -/
theorem planarWirtingerDerivBar_conj_fun (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ conj (f w)) z = conj (planarWirtingerDeriv f z) := by
  have h := congrArg conj (planarWirtingerDeriv_conj_fun (fun w ↦ conj (f w)) z)
  simpa using h.symm

/-- Chain rule for `planarWirtingerDeriv` under real rescaling `w ↦ f (w / t)` (`t ≠ 0`). -/
theorem planarWirtingerDeriv_comp_div_real {f : ℂ → ℂ} {t : ℝ} (ht : t ≠ 0) {z : ℂ}
    (hf : DifferentiableAt ℝ f (z / (t : ℂ))) :
    planarWirtingerDeriv (fun w ↦ f (w / (t : ℂ))) z =
      (1 / (t : ℂ)) * planarWirtingerDeriv f (z / (t : ℂ)) := by
  have _ := ht
  have hF : DifferentiableAt ℂ (fun w : ℂ ↦ w / (t : ℂ)) z :=
    DifferentiableAt.div_const differentiableAt_id (t : ℂ)
  have hcomp : (fun w ↦ f (w / (t : ℂ))) = f ∘ (fun w : ℂ ↦ w / (t : ℂ)) := rfl
  rw [hcomp, planarWirtingerDeriv_comp (g := f) (F := fun w : ℂ ↦ w / (t : ℂ))
    hf (hF.restrictScalars ℝ)]
  rw [planarWirtingerDerivBar_of_differentiableAt hF,
    planarWirtingerDeriv_of_differentiableAt hF]
  have hd : deriv (fun w : ℂ ↦ w / (t : ℂ)) z = 1 / (t : ℂ) := by
    simp
  rw [hd]
  simp only [map_zero]
  ring

/-- Chain rule for `planarWirtingerDerivBar` under real rescaling `w ↦ f (w / t)` (`t ≠ 0`). -/
theorem planarWirtingerDerivBar_comp_div_real {f : ℂ → ℂ} {t : ℝ} (ht : t ≠ 0) {z : ℂ}
    (hf : DifferentiableAt ℝ f (z / (t : ℂ))) :
    planarWirtingerDerivBar (fun w ↦ f (w / (t : ℂ))) z =
      (1 / (t : ℂ)) * planarWirtingerDerivBar f (z / (t : ℂ)) := by
  have _ := ht
  have hF : DifferentiableAt ℂ (fun w : ℂ ↦ w / (t : ℂ)) z :=
    DifferentiableAt.div_const differentiableAt_id (t : ℂ)
  have hcomp : (fun w ↦ f (w / (t : ℂ))) = f ∘ (fun w : ℂ ↦ w / (t : ℂ)) := rfl
  rw [hcomp, planarWirtingerDerivBar_comp (g := f) (F := fun w : ℂ ↦ w / (t : ℂ))
    hf (hF.restrictScalars ℝ)]
  rw [planarWirtingerDerivBar_of_differentiableAt hF,
    planarWirtingerDeriv_of_differentiableAt hF]
  have hd : deriv (fun w : ℂ ↦ w / (t : ℂ)) z = 1 / (t : ℂ) := by
    simp
  have hconj : conj ((1 : ℂ) / (t : ℂ)) = 1 / (t : ℂ) := by
    simp [Complex.conj_ofReal]
  rw [hd, hconj]
  ring

/-- `\partial (\exp(a z^2)) = 2 a z \exp(a z^2)`. -/
theorem planarWirtingerDeriv_cexp_mul_sq (a z : ℂ) :
    planarWirtingerDeriv (fun w ↦ Complex.exp (a * w ^ 2)) z =
      2 * a * z * Complex.exp (a * z ^ 2) := by
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (a * w ^ 2))
      (Complex.exp (a * z ^ 2) * (a * (2 * z ^ (2 - 1) * 1))) z :=
    (((hasDerivAt_id z).pow 2).const_mul a).cexp
  rw [planarWirtingerDeriv_of_hasDerivAt hd]
  simp only [Nat.add_one_sub_one, pow_one, mul_one]
  ring

/-- `\bar{\partial} (\exp(a \bar{z}^2)) = 2 a \bar{z} \exp(a \bar{z}^2)`. -/
theorem planarWirtingerDerivBar_cexp_mul_conj_sq (a z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ Complex.exp (a * conj w ^ 2)) z =
      2 * a * conj z * Complex.exp (a * conj z ^ 2) := by
  have heq : (fun w ↦ Complex.exp (a * conj w ^ 2)) =
      fun w ↦ conj (Complex.exp (conj a * w ^ 2)) := by
    ext w
    rw [← Complex.exp_conj]
    simp [map_mul, map_pow]
  rw [heq, planarWirtingerDerivBar_conj_fun, planarWirtingerDeriv_cexp_mul_sq]
  simp only [map_mul, map_ofNat, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply,
    ← Complex.exp_conj]

/-! ### Two-dimensional Dirac operators and pseudo-conformal covariance -/

/-- A spinor `\Psi = (\psi_1, \psi_2)` solves the two-dimensional Dirac equation
`\mathcal{D}\Psi = 0` with potential `U : ℂ → ℂ`, i.e.
`\partial \psi_2 + U \psi_1 = 0` and `-\bar{\partial}\psi_1 + \bar{U}\psi_2 = 0`. -/
def IsDiracSol (U ψ₁ ψ₂ : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, planarWirtingerDeriv ψ₂ z + U z * ψ₁ z = 0 ∧
    -planarWirtingerDerivBar ψ₁ z + conj (U z) * ψ₂ z = 0

theorem isDiracSol_iff (U ψ₁ ψ₂ : ℂ → ℂ) :
    IsDiracSol U ψ₁ ψ₂ ↔
      ∀ z : ℂ, planarWirtingerDeriv ψ₂ z + U z * ψ₁ z = 0 ∧
        -planarWirtingerDerivBar ψ₁ z + conj (U z) * ψ₂ z = 0 :=
  Iff.rfl

/-- A spinor `\Phi = (\varphi_1, \varphi_2)` solves the dual Dirac equation
`\mathcal{D}^\vee \Phi = 0` with potential `U : ℂ → ℂ`, obtained from `\mathcal{D}` by
swapping `U` and `\bar{U}`. -/
def IsDualDiracSol (U φ₁ φ₂ : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, planarWirtingerDeriv φ₂ z + conj (U z) * φ₁ z = 0 ∧
    -planarWirtingerDerivBar φ₁ z + U z * φ₂ z = 0

/-- `\mathcal{D}^\vee` with potential `U` coincides with `\mathcal{D}` with potential `\bar{U}`. -/
theorem isDualDiracSol_iff_isDiracSol_conj (U φ₁ φ₂ : ℂ → ℂ) :
    IsDualDiracSol U φ₁ φ₂ ↔ IsDiracSol (fun z ↦ conj (U z)) φ₁ φ₂ := by
  simp [IsDualDiracSol, IsDiracSol]

/-- When `U` is real-valued (`conj (U z) = U z`), if `(\psi_1, \psi_2)` solves
`\mathcal{D}_U \Psi = 0`, then its quaternionic partner `(-\bar{\psi}_2, \bar{\psi}_1)` also solves
`\mathcal{D}_U \Psi = 0`. -/
theorem IsDiracSol.quaternionicPartner {U ψ₁ ψ₂ : ℂ → ℂ}
    (hU : ∀ z : ℂ, conj (U z) = U z) (hsol : IsDiracSol U ψ₁ ψ₂) :
    IsDiracSol U (fun z ↦ -conj (ψ₂ z)) (fun z ↦ conj (ψ₁ z)) := by
  intro z
  obtain ⟨heq1, heq2⟩ := hsol z
  have hdψ₂ : planarWirtingerDeriv ψ₂ z = -(U z * ψ₁ z) := eq_neg_of_add_eq_zero_left heq1
  have hbψ₁ : planarWirtingerDerivBar ψ₁ z = conj (U z) * ψ₂ z := by linear_combination -heq2
  constructor
  · rw [planarWirtingerDeriv_conj_fun, hbψ₁, hU z]
    simp only [map_mul, hU z]
    ring
  · have hneg : (fun w ↦ -conj (ψ₂ w)) = fun w ↦ (-1 : ℂ) * conj (ψ₂ w) := by ext w; ring
    rw [hneg, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_conj_fun, hdψ₂]
    simp only [map_neg, map_mul, hU z]
    ring

/-- General stationary pseudo-conformal transformation of a potential `U` with real phase
parameter `\alpha`:
`\widetilde{U}_\alpha(z, t) = \frac{1}{t} e^{i\alpha \frac{z^2 + \bar{z}^2}{t}} U(z/t)`. -/
noncomputable def pseudoConformalPotentialPhase (α : ℝ) (U : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (1 / (t : ℂ)) * Complex.exp (I * (α : ℂ) * (z ^ 2 + conj z ^ 2) / (t : ℂ)) *
    U (z / (t : ℂ))

theorem pseudoConformalPotentialPhase_apply (α : ℝ) (U : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPotentialPhase α U t z =
      (1 / (t : ℂ)) * Complex.exp (I * (α : ℂ) * (z ^ 2 + conj z ^ 2) / (t : ℂ)) *
        U (z / (t : ℂ)) := by
  unfold pseudoConformalPotentialPhase
  rfl

/-- General pseudo-conformal transformation of `\psi_1` with phase parameter `\alpha`. -/
noncomputable def pseudoConformalPsi₁Phase (α : ℝ) (ψ₁ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) * ψ₁ (z / (t : ℂ))

/-- General pseudo-conformal transformation of `\psi_2` with phase parameter `\alpha`. -/
noncomputable def pseudoConformalPsi₂Phase (α : ℝ) (ψ₂ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) * ψ₂ (z / (t : ℂ))

/-- General pseudo-conformal transformation of `\varphi_1` with phase parameter `\alpha`. -/
noncomputable def pseudoConformalPhi₁Phase (α : ℝ) (φ₁ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I * (α : ℂ) * z ^ 2 / (t : ℂ)) * φ₁ (z / (t : ℂ))

/-- General pseudo-conformal transformation of `\varphi_2` with phase parameter `\alpha`. -/
noncomputable def pseudoConformalPhi₂Phase (α : ℝ) (φ₂ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) * φ₂ (z / (t : ℂ))

/-- Section 2 stationary pseudo-conformal transformation of `U` (`\alpha = -1/8`). -/
noncomputable def pseudoConformalPotential (U : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (1 / (t : ℂ)) * Complex.exp (-I * (z ^ 2 + conj z ^ 2) / (8 * (t : ℂ))) * U (z / (t : ℂ))

theorem pseudoConformalPotential_apply (U : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPotential U t z =
      (1 / (t : ℂ)) * Complex.exp (-I * (z ^ 2 + conj z ^ 2) / (8 * (t : ℂ))) *
        U (z / (t : ℂ)) := by
  unfold pseudoConformalPotential
  rfl

/-- Section 2 pseudo-conformal transformation of `\psi_1` (`\alpha = -1/8`). -/
noncomputable def pseudoConformalPsi₁ (ψ₁ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I * z ^ 2 / (8 * (t : ℂ))) * ψ₁ (z / (t : ℂ))

/-- Section 2 pseudo-conformal transformation of `\psi_2` (`\alpha = -1/8`). -/
noncomputable def pseudoConformalPsi₂ (ψ₂ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-I * conj z ^ 2 / (8 * (t : ℂ))) * ψ₂ (z / (t : ℂ))

/-- Section 2 pseudo-conformal transformation of `\varphi_1` (`\alpha = -1/8`). -/
noncomputable def pseudoConformalPhi₁ (φ₁ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-I * z ^ 2 / (8 * (t : ℂ))) * φ₁ (z / (t : ℂ))

/-- Section 2 pseudo-conformal transformation of `\varphi_2` (`\alpha = -1/8`). -/
noncomputable def pseudoConformalPhi₂ (φ₂ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I * conj z ^ 2 / (8 * (t : ℂ))) * φ₂ (z / (t : ℂ))

theorem pseudoConformalPotential_eq_phase (U : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPotential U t z = pseudoConformalPotentialPhase (-1 / 8) U t z := by
  unfold pseudoConformalPotential pseudoConformalPotentialPhase
  push_cast
  congr 2
  ring_nf

theorem pseudoConformalPsi₁_eq_phase (ψ₁ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPsi₁ ψ₁ t z = pseudoConformalPsi₁Phase (-1 / 8) ψ₁ t z := by
  unfold pseudoConformalPsi₁ pseudoConformalPsi₁Phase
  push_cast
  congr 2
  ring

theorem pseudoConformalPsi₂_eq_phase (ψ₂ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPsi₂ ψ₂ t z = pseudoConformalPsi₂Phase (-1 / 8) ψ₂ t z := by
  unfold pseudoConformalPsi₂ pseudoConformalPsi₂Phase
  push_cast
  congr 2
  ring

theorem pseudoConformalPhi₁_eq_phase (φ₁ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPhi₁ φ₁ t z = pseudoConformalPhi₁Phase (-1 / 8) φ₁ t z := by
  unfold pseudoConformalPhi₁ pseudoConformalPhi₁Phase
  push_cast
  congr 2
  ring

theorem pseudoConformalPhi₂_eq_phase (φ₂ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPhi₂ φ₂ t z = pseudoConformalPhi₂Phase (-1 / 8) φ₂ t z := by
  unfold pseudoConformalPhi₂ pseudoConformalPhi₂Phase
  push_cast
  congr 2
  ring

private lemma exp_phase_sum_sq_split (α t : ℝ) (z : ℂ) :
    Complex.exp (I * (α : ℂ) * (z ^ 2 + conj z ^ 2) / (t : ℂ)) =
      Complex.exp (I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
        Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma conj_exp_phase_sum_sq_split (α t : ℝ) (z : ℂ) :
    conj (Complex.exp (I * (α : ℂ) * (z ^ 2 + conj z ^ 2) / (t : ℂ))) =
      Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
        Complex.exp (-I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, conj_I, map_add, map_pow, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Complex.conj_ofReal]
  ring_nf

/-- **Dirac covariance for general phase parameter `\alpha`**: if `\Psi = (\psi_1, \psi_2)` is
real-differentiable and solves `\mathcal{D}_U \Psi = 0`, then for every `t \neq 0`, the
pseudo-conformally transformed spinor solves
`\mathcal{D}_{\widetilde{U}_\alpha} \widetilde{\Psi}_\alpha = 0`. -/
theorem pseudoConformal_isDiracSol_phase (α : ℝ) {U ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : Differentiable ℝ ψ₁) (hψ₂ : Differentiable ℝ ψ₂)
    (hsol : IsDiracSol U ψ₁ ψ₂) {t : ℝ} (ht : t ≠ 0) :
    IsDiracSol (pseudoConformalPotentialPhase α U t)
      (pseudoConformalPsi₁Phase α ψ₁ t) (pseudoConformalPsi₂Phase α ψ₂ t) := by
  intro z
  have hdiv : Differentiable ℝ (fun w : ℂ ↦ w / (t : ℂ)) :=
    (differentiable_id.div_const (t : ℂ)).restrictScalars ℝ
  have h1 : DifferentiableAt ℝ
      (fun w ↦ Complex.exp (-I * (α : ℂ) * w ^ 2 / (t : ℂ))) z := by fun_prop
  have h2 : DifferentiableAt ℝ
      (fun w ↦ Complex.exp (I * (α : ℂ) * conj w ^ 2 / (t : ℂ))) z := by
    have : (fun w ↦ Complex.exp (I * (α : ℂ) * conj w ^ 2 / (t : ℂ))) =
        Complex.exp ∘ (fun w ↦ I * (α : ℂ) * (conjCLE w) ^ 2 / (t : ℂ)) := rfl
    rw [this]
    exact Complex.differentiable_exp.differentiableAt.comp z (by fun_prop)
  have hψ₁s : DifferentiableAt ℝ (fun w ↦ ψ₁ (w / (t : ℂ))) z := (hψ₁.comp hdiv).differentiableAt
  have hψ₂s : DifferentiableAt ℝ (fun w ↦ ψ₂ (w / (t : ℂ))) z := (hψ₂.comp hdiv).differentiableAt
  obtain ⟨heq1, heq2⟩ := hsol (z / (t : ℂ))
  constructor
  · unfold pseudoConformalPsi₂Phase pseudoConformalPsi₁Phase pseudoConformalPotentialPhase
    have ha : (fun w ↦ Complex.exp (I * (α : ℂ) * conj w ^ 2 / (t : ℂ))) =
        (fun w ↦ Complex.exp ((I * (α : ℂ) / (t : ℂ)) * conj w ^ 2)) := by
      ext w; congr 1; ring
    have hb : (fun w ↦ Complex.exp ((I * (α : ℂ) / (t : ℂ)) * conj w ^ 2)) =
        fun w ↦ conj (Complex.exp (conj (I * (α : ℂ) / (t : ℂ)) * w ^ 2)) := by
      ext w; rw [← Complex.exp_conj]; simp [map_mul, map_pow]
    have hzero : planarWirtingerDeriv
        (fun w ↦ Complex.exp (I * (α : ℂ) * conj w ^ 2 / (t : ℂ))) z = 0 := by
      rw [ha, hb, planarWirtingerDeriv_conj_fun,
        planarWirtingerDerivBar_of_differentiableAt (by fun_prop), map_zero]
    rw [planarWirtingerDeriv_mul h2 hψ₂s, hzero, zero_mul, add_zero,
      planarWirtingerDeriv_comp_div_real ht (hψ₂.differentiableAt), exp_phase_sum_sq_split]
    have hcan : Complex.exp (I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
        Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : I * (α : ℂ) * z ^ 2 / (t : ℂ) + -I * (α : ℂ) * z ^ 2 / (t : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) *
          ((1 / (t : ℂ)) * planarWirtingerDeriv ψ₂ (z / (t : ℂ))) +
          1 / (t : ℂ) * (Complex.exp (I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
            Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ))) *
          U (z / (t : ℂ)) *
          (Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) * ψ₁ (z / (t : ℂ)))
        = (1 / (t : ℂ)) * Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) *
            (planarWirtingerDeriv ψ₂ (z / (t : ℂ)) +
              (Complex.exp (I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
                Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ))) *
              (U (z / (t : ℂ)) * ψ₁ (z / (t : ℂ)))) := by ring
      _ = 0 := by rw [hcan, one_mul, heq1, mul_zero]
  · unfold pseudoConformalPsi₁Phase pseudoConformalPsi₂Phase pseudoConformalPotentialPhase
    have hzero : planarWirtingerDerivBar
        (fun w ↦ Complex.exp (-I * (α : ℂ) * w ^ 2 / (t : ℂ))) z = 0 :=
      planarWirtingerDerivBar_of_differentiableAt (by fun_prop)
    rw [planarWirtingerDerivBar_mul h1 hψ₁s, hzero, zero_mul, add_zero,
      planarWirtingerDerivBar_comp_div_real ht (hψ₁.differentiableAt)]
    simp only [map_mul, map_div₀, map_one, Complex.conj_ofReal]
    rw [conj_exp_phase_sum_sq_split]
    have hcan : Complex.exp (-I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) *
        Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : -I * (α : ℂ) * conj z ^ 2 / (t : ℂ) +
          I * (α : ℂ) * conj z ^ 2 / (t : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc -(Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
          ((1 / (t : ℂ)) * planarWirtingerDerivBar ψ₁ (z / (t : ℂ)))) +
          1 / (t : ℂ) * (Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
            Complex.exp (-I * (α : ℂ) * conj z ^ 2 / (t : ℂ))) *
          conj (U (z / (t : ℂ))) *
          (Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) * ψ₂ (z / (t : ℂ)))
        = (1 / (t : ℂ)) * Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
            (-planarWirtingerDerivBar ψ₁ (z / (t : ℂ)) +
              (Complex.exp (-I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) *
                Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ))) *
              (conj (U (z / (t : ℂ))) * ψ₂ (z / (t : ℂ)))) := by ring
      _ = 0 := by rw [hcan, one_mul, heq2, mul_zero]

/-- **Dual Dirac covariance for general phase parameter `\alpha`**. -/
theorem pseudoConformal_isDualDiracSol_phase (α : ℝ) {U φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂)
    (hsol : IsDualDiracSol U φ₁ φ₂) {t : ℝ} (ht : t ≠ 0) :
    IsDualDiracSol (pseudoConformalPotentialPhase α U t)
      (pseudoConformalPhi₁Phase α φ₁ t) (pseudoConformalPhi₂Phase α φ₂ t) := by
  rw [isDualDiracSol_iff_isDiracSol_conj] at hsol ⊢
  have heqU : (fun z ↦ conj (pseudoConformalPotentialPhase α U t z)) =
      pseudoConformalPotentialPhase (-α) (fun z ↦ conj (U z)) t := by
    ext z
    unfold pseudoConformalPotentialPhase
    simp only [map_mul, map_div₀, map_one, Complex.conj_ofReal, ← Complex.exp_conj,
      conj_I, map_add, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.ofReal_neg]
    congr 2
    ring_nf
  have heq1 : pseudoConformalPhi₁Phase α φ₁ t = pseudoConformalPsi₁Phase (-α) φ₁ t := by
    ext z; unfold pseudoConformalPhi₁Phase pseudoConformalPsi₁Phase
    simp only [Complex.ofReal_neg]; congr 2; ring
  have heq2 : pseudoConformalPhi₂Phase α φ₂ t = pseudoConformalPsi₂Phase (-α) φ₂ t := by
    ext z; unfold pseudoConformalPhi₂Phase pseudoConformalPsi₂Phase
    simp only [Complex.ofReal_neg]; congr 2; ring
  rw [heqU, heq1, heq2]
  exact pseudoConformal_isDiracSol_phase (-α) hφ₁ hφ₂ hsol ht

/-- **Section 2, First Observation (Dirac covariance)**: if `\Psi = (\psi_1, \psi_2)` is
real-differentiable and solves `\mathcal{D}_U \Psi = 0`, then for every `t \neq 0`, the
pseudo-conformally transformed spinor solves
`\mathcal{D}_{\widetilde{U}} \widetilde{\Psi} = 0`. -/
theorem pseudoConformal_isDiracSol {U ψ₁ ψ₂ : ℂ → ℂ} (hψ₁ : Differentiable ℝ ψ₁)
    (hψ₂ : Differentiable ℝ ψ₂) (hsol : IsDiracSol U ψ₁ ψ₂) {t : ℝ} (ht : t ≠ 0) :
    IsDiracSol (pseudoConformalPotential U t) (pseudoConformalPsi₁ ψ₁ t)
      (pseudoConformalPsi₂ ψ₂ t) := by
  have h := pseudoConformal_isDiracSol_phase (-1 / 8) hψ₁ hψ₂ hsol ht
  have hU : pseudoConformalPotential U t = pseudoConformalPotentialPhase (-1 / 8) U t :=
    funext (pseudoConformalPotential_eq_phase U t)
  have h1 : pseudoConformalPsi₁ ψ₁ t = pseudoConformalPsi₁Phase (-1 / 8) ψ₁ t :=
    funext (pseudoConformalPsi₁_eq_phase ψ₁ t)
  have h2 : pseudoConformalPsi₂ ψ₂ t = pseudoConformalPsi₂Phase (-1 / 8) ψ₂ t :=
    funext (pseudoConformalPsi₂_eq_phase ψ₂ t)
  rwa [hU, h1, h2]

/-- **Section 2, First Observation (Dual Dirac covariance)**: if `\Phi = (\varphi_1, \varphi_2)`
is real-differentiable and solves `\mathcal{D}_U^\vee \Phi = 0`, then for every `t \neq 0`, the
pseudo-conformally transformed spinor solves
`\mathcal{D}_{\widetilde{U}}^\vee \widetilde{\Phi} = 0`. -/
theorem pseudoConformal_isDualDiracSol {U φ₁ φ₂ : ℂ → ℂ} (hφ₁ : Differentiable ℝ φ₁)
    (hφ₂ : Differentiable ℝ φ₂) (hsol : IsDualDiracSol U φ₁ φ₂) {t : ℝ} (ht : t ≠ 0) :
    IsDualDiracSol (pseudoConformalPotential U t) (pseudoConformalPhi₁ φ₁ t)
      (pseudoConformalPhi₂ φ₂ t) := by
  have h := pseudoConformal_isDualDiracSol_phase (-1 / 8) hφ₁ hφ₂ hsol ht
  have hU : pseudoConformalPotential U t = pseudoConformalPotentialPhase (-1 / 8) U t :=
    funext (pseudoConformalPotential_eq_phase U t)
  have h1 : pseudoConformalPhi₁ φ₁ t = pseudoConformalPhi₁Phase (-1 / 8) φ₁ t :=
    funext (pseudoConformalPhi₁_eq_phase φ₁ t)
  have h2 : pseudoConformalPhi₂ φ₂ t = pseudoConformalPhi₂Phase (-1 / 8) φ₂ t :=
    funext (pseudoConformalPhi₂_eq_phase φ₂ t)
  rwa [hU, h1, h2]

/-! ### Davey--Stewartson II (DSII) system -/

/-- A pair of time-dependent fields `(U, V)` satisfies the Davey--Stewartson II (DSII) system
at `(t, z)`:
`U_t = i(U_{zz} + U_{\bar{z}\bar{z}} + (V + \bar{V}) U)` and `V_{\bar{z}} = 2(|U|^2)_z`. -/
def IsDSIISolution (U V : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) : Prop :=
  deriv (fun s ↦ U s z) t =
      I * (planarWirtingerDeriv (fun w ↦ planarWirtingerDeriv (U t) w) z +
        planarWirtingerDerivBar (fun w ↦ planarWirtingerDerivBar (U t) w) z +
        (V t z + conj (V t z)) * U t z) ∧
    planarWirtingerDerivBar (V t) z = 2 * planarWirtingerDeriv (fun w ↦ ((‖U t w‖ ^ 2 : ℝ) : ℂ)) z

theorem isDSIISolution_iff (U V : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) :
    IsDSIISolution U V t z ↔
      deriv (fun s ↦ U s z) t =
          I * (planarWirtingerDeriv (fun w ↦ planarWirtingerDeriv (U t) w) z +
            planarWirtingerDerivBar (fun w ↦ planarWirtingerDerivBar (U t) w) z +
            (V t z + conj (V t z)) * U t z) ∧
        planarWirtingerDerivBar (V t) z =
          2 * planarWirtingerDeriv (fun w ↦ ((‖U t w‖ ^ 2 : ℝ) : ℂ)) z :=
  Iff.rfl

/-! ### Quaternionic matrix identification of `ℝ⁴` and Weierstrass representation -/

/-- Quaternionic `2 × 2` complex matrix representing a point
`(x^1, x^2, x^3, x^4) \in \mathbb{R}^4`:
`\begin{pmatrix} i x^3 + x^4 & -x^1 - i x^2 \\ x^1 - i x^2 & -i x^3 + x^4 \end{pmatrix}`. -/
noncomputable def quatMat (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => I * (x 2 : ℂ) + (x 3 : ℂ)
    | 0, 1 => -(x 0 : ℂ) - I * (x 1 : ℂ)
    | 1, 0 => (x 0 : ℂ) - I * (x 1 : ℂ)
    | 1, 1 => -I * (x 2 : ℂ) + (x 3 : ℂ)

@[simp]
theorem quatMat_zero_zero (x : EuclideanSpace ℝ (Fin 4)) :
    quatMat x 0 0 = I * (x 2 : ℂ) + (x 3 : ℂ) := by
  simp [quatMat]

@[simp]
theorem quatMat_zero_one (x : EuclideanSpace ℝ (Fin 4)) :
    quatMat x 0 1 = -(x 0 : ℂ) - I * (x 1 : ℂ) := by
  simp [quatMat]

@[simp]
theorem quatMat_one_zero (x : EuclideanSpace ℝ (Fin 4)) :
    quatMat x 1 0 = (x 0 : ℂ) - I * (x 1 : ℂ) := by
  simp [quatMat]

@[simp]
theorem quatMat_one_one (x : EuclideanSpace ℝ (Fin 4)) :
    quatMat x 1 1 = -I * (x 2 : ℂ) + (x 3 : ℂ) := by
  simp [quatMat]

/-- Complex coordinate `w_1 = x^1 + i x^2` extracted from `quatMat x`. -/
theorem quatMat_w₁ (x : EuclideanSpace ℝ (Fin 4)) :
    (x 0 : ℂ) + I * (x 1 : ℂ) = -quatMat x 0 1 := by
  simp only [quatMat_zero_one]
  ring

/-- Complex coordinate `w_2 = x^3 + i x^4` extracted from `quatMat x`. -/
theorem quatMat_w₂ (x : EuclideanSpace ℝ (Fin 4)) :
    (x 2 : ℂ) + I * (x 3 : ℂ) = I * quatMat x 1 1 := by
  simp only [quatMat_one_one]
  calc (x 2 : ℂ) + I * (x 3 : ℂ) = -(I * I) * (x 2 : ℂ) + I * (x 3 : ℂ) := by
        rw [I_mul_I]
        ring
    _ = I * (-I * (x 2 : ℂ) + (x 3 : ℂ)) := by ring

/-- `quatMat` is injective on `EuclideanSpace ℝ (Fin 4)`. -/
theorem quatMat_injective : Function.Injective quatMat := by
  intro x y h
  ext i
  fin_cases i
  · have h10 := congrArg (fun M ↦ (M 1 0).re) h
    simpa using h10
  · have h10 := congrArg (fun M ↦ -(M 1 0).im) h
    simpa using h10
  · have h00 := congrArg (fun M ↦ (M 0 0).im) h
    simpa using h00
  · have h00 := congrArg (fun M ↦ (M 0 0).re) h
    simpa using h00

/-- A point `x \in \mathbb{R}^4` lies in the hyperplane `x^4 = 0` iff `quatMat x` is traceless. -/
theorem quatMat_x₄_eq_zero_iff_trace_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    x 3 = 0 ↔ Matrix.trace (quatMat x) = 0 := by
  rw [Matrix.trace_fin_two]
  simp only [quatMat_zero_zero, quatMat_one_one]
  constructor
  · intro hx
    simp [hx]
  · intro htr
    have hsum : (2 : ℂ) * (x 3 : ℂ) = 0 := by linear_combination htr
    have hxC : (x 3 : ℂ) = 0 := (mul_eq_zero.mp hsum).resolve_left two_ne_zero
    exact Complex.ofReal_eq_zero.mp hxC

/-- The `dz`-coefficient matrix of the Weierstrass spinor `1`-form `\Omega(\Phi, \Psi)`:
`i \begin{pmatrix} \psi_1 \bar{\varphi}_2 & -\bar{\psi}_2 \bar{\varphi}_2 \\
\psi_1 \varphi_1 & -\bar{\psi}_2 \varphi_1 \end{pmatrix}`. -/
noncomputable def weierstrassDz (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => I * (ψ₁ z * conj (φ₂ z))
    | 0, 1 => I * (-conj (ψ₂ z) * conj (φ₂ z))
    | 1, 0 => I * (ψ₁ z * φ₁ z)
    | 1, 1 => I * (-conj (ψ₂ z) * φ₁ z)

/-- The `d\bar{z}`-coefficient matrix of the Weierstrass spinor `1`-form `\Omega(\Phi, \Psi)`:
`i \begin{pmatrix} \psi_2 \bar{\varphi}_1 & \bar{\psi}_1 \bar{\varphi}_1 \\
-\psi_2 \varphi_2 & -\bar{\psi}_1 \varphi_2 \end{pmatrix}`. -/
noncomputable def weierstrassDbar (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => I * (ψ₂ z * conj (φ₁ z))
    | 0, 1 => I * (conj (ψ₁ z) * conj (φ₁ z))
    | 1, 0 => I * (-ψ₂ z * φ₂ z)
    | 1, 1 => I * (-conj (ψ₁ z) * φ₂ z)

/-- A matrix-valued map `S : ℂ → Matrix (Fin 2) (Fin 2) ℂ` is a Weierstrass surface potential
for the spinor pair `(\Phi, \Psi)` if `\partial S = A(\Phi, \Psi)` and
`\bar{\partial} S = B(\Phi, \Psi)` entrywise on `ℂ`. -/
def IsWeierstrassSurface (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (S : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (z : ℂ) (j k : Fin 2),
    planarWirtingerDeriv (fun w ↦ S w j k) z = weierstrassDz φ₁ φ₂ ψ₁ ψ₂ z j k ∧
      planarWirtingerDerivBar (fun w ↦ S w j k) z = weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ z j k

/-- Differential-form characterization of `IsWeierstrassSurface`: `S` is a Weierstrass surface
potential iff `dS(v) = A(\Phi, \Psi) v + B(\Phi, \Psi) \bar{v}` entrywise for all
`z, v \in \mathbb{C}`. -/
theorem isWeierstrassSurface_iff_fderiv (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ)
    (S : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsWeierstrassSurface φ₁ φ₂ ψ₁ ψ₂ S ↔
      ∀ (z v : ℂ) (j k : Fin 2),
        fderiv ℝ (fun w ↦ S w j k) z v =
          weierstrassDz φ₁ φ₂ ψ₁ ψ₂ z j k * v +
            weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ z j k * conj v := by
  constructor
  · intro hS z v j k
    obtain ⟨hA, hB⟩ := hS z j k
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, hA, hB]
  · intro hfd z j k
    constructor
    · rw [planarWirtingerDeriv_eq_fderiv, hfd z 1 j k, hfd z I j k]
      simp only [conj_I, map_one]
      linear_combination -(1 / 2 : ℂ) * weierstrassDz φ₁ φ₂ ψ₁ ψ₂ z j k * I_sq +
        (1 / 2 : ℂ) * weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ z j k * I_sq
    · rw [planarWirtingerDerivBar_eq_fderiv, hfd z 1 j k, hfd z I j k]
      simp only [conj_I, map_one]
      linear_combination (1 / 2 : ℂ) * weierstrassDz φ₁ φ₂ ψ₁ ψ₂ z j k * I_sq -
        (1 / 2 : ℂ) * weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ z j k * I_sq

/-- **Integrability (closure) of the Weierstrass `1`-form**: whenever `\Psi` solves
`\mathcal{D}_U \Psi = 0` and `\Phi` solves `\mathcal{D}_U^\vee \Phi = 0` with
real-differentiable components, `\bar{\partial} A(\Phi, \Psi) = \partial B(\Phi, \Psi)`. -/
theorem weierstrassForm_closed {U ψ₁ ψ₂ φ₁ φ₂ : ℂ → ℂ}
    (hψ₁ : Differentiable ℝ ψ₁) (hψ₂ : Differentiable ℝ ψ₂)
    (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂)
    (hΨ : IsDiracSol U ψ₁ ψ₂) (hΦ : IsDualDiracSol U φ₁ φ₂) (z : ℂ) (j k : Fin 2) :
    planarWirtingerDerivBar (fun w ↦ weierstrassDz φ₁ φ₂ ψ₁ ψ₂ w j k) z =
      planarWirtingerDeriv (fun w ↦ weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ w j k) z := by
  have hcψ₁ : Differentiable ℝ (fun w ↦ conj (ψ₁ w)) := conjCLE.differentiable.comp hψ₁
  have hcψ₂ : Differentiable ℝ (fun w ↦ conj (ψ₂ w)) := conjCLE.differentiable.comp hψ₂
  have hcφ₁ : Differentiable ℝ (fun w ↦ conj (φ₁ w)) := conjCLE.differentiable.comp hφ₁
  have hcφ₂ : Differentiable ℝ (fun w ↦ conj (φ₂ w)) := conjCLE.differentiable.comp hφ₂
  obtain ⟨hD1, hD2⟩ := hΨ z
  obtain ⟨hV1, hV2⟩ := hΦ z
  have hdψ₂ : planarWirtingerDeriv ψ₂ z = -(U z * ψ₁ z) := eq_neg_of_add_eq_zero_left hD1
  have hbψ₁ : planarWirtingerDerivBar ψ₁ z = conj (U z) * ψ₂ z := by linear_combination -hD2
  have hdφ₂ : planarWirtingerDeriv φ₂ z = -(conj (U z) * φ₁ z) := eq_neg_of_add_eq_zero_left hV1
  have hbφ₁ : planarWirtingerDerivBar φ₁ z = U z * φ₂ z := by linear_combination -hV2
  fin_cases j <;> fin_cases k
  · change planarWirtingerDerivBar (fun w ↦ I * (ψ₁ w * conj (φ₂ w))) z =
      planarWirtingerDeriv (fun w ↦ I * (ψ₂ w * conj (φ₁ w))) z
    rw [planarWirtingerDerivBar_const_mul, planarWirtingerDeriv_const_mul,
      planarWirtingerDerivBar_mul (hψ₁ z) (hcφ₂ z), planarWirtingerDeriv_mul (hψ₂ z) (hcφ₁ z),
      planarWirtingerDerivBar_conj_fun, planarWirtingerDeriv_conj_fun,
      hbψ₁, hdφ₂, hdψ₂, hbφ₁]
    simp only [map_neg, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · change planarWirtingerDerivBar (fun w ↦ I * (-conj (ψ₂ w) * conj (φ₂ w))) z =
      planarWirtingerDeriv (fun w ↦ I * (conj (ψ₁ w) * conj (φ₁ w))) z
    have hneg : (fun w ↦ -conj (ψ₂ w)) = fun w ↦ (-1 : ℂ) * conj (ψ₂ w) := by ext w; ring
    have hnegD : DifferentiableAt ℝ (fun w ↦ -conj (ψ₂ w)) z := (hcψ₂ z).neg
    rw [planarWirtingerDerivBar_const_mul, planarWirtingerDeriv_const_mul,
      planarWirtingerDerivBar_mul hnegD (hcφ₂ z), planarWirtingerDeriv_mul (hcψ₁ z) (hcφ₁ z),
      hneg, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_conj_fun,
      planarWirtingerDerivBar_conj_fun, planarWirtingerDeriv_conj_fun,
      planarWirtingerDeriv_conj_fun, hdψ₂, hdφ₂, hbψ₁, hbφ₁]
    simp only [map_neg, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · change planarWirtingerDerivBar (fun w ↦ I * (ψ₁ w * φ₁ w)) z =
      planarWirtingerDeriv (fun w ↦ I * (-ψ₂ w * φ₂ w)) z
    have hneg : (fun w ↦ -ψ₂ w) = fun w ↦ (-1 : ℂ) * ψ₂ w := by ext w; ring
    have hnegD : DifferentiableAt ℝ (fun w ↦ -ψ₂ w) z := (hψ₂ z).neg
    rw [planarWirtingerDerivBar_const_mul, planarWirtingerDeriv_const_mul,
      planarWirtingerDerivBar_mul (hψ₁ z) (hφ₁ z), planarWirtingerDeriv_mul hnegD (hφ₂ z),
      hneg, planarWirtingerDeriv_const_mul, hbψ₁, hbφ₁, hdψ₂, hdφ₂]
    ring
  · change planarWirtingerDerivBar (fun w ↦ I * (-conj (ψ₂ w) * φ₁ w)) z =
      planarWirtingerDeriv (fun w ↦ I * (-conj (ψ₁ w) * φ₂ w)) z
    have hneg2 : (fun w ↦ -conj (ψ₂ w)) = fun w ↦ (-1 : ℂ) * conj (ψ₂ w) := by ext w; ring
    have hneg1 : (fun w ↦ -conj (ψ₁ w)) = fun w ↦ (-1 : ℂ) * conj (ψ₁ w) := by ext w; ring
    have hneg2D : DifferentiableAt ℝ (fun w ↦ -conj (ψ₂ w)) z := (hcψ₂ z).neg
    have hneg1D : DifferentiableAt ℝ (fun w ↦ -conj (ψ₁ w)) z := (hcψ₁ z).neg
    rw [planarWirtingerDerivBar_const_mul, planarWirtingerDeriv_const_mul,
      planarWirtingerDerivBar_mul hneg2D (hφ₁ z), planarWirtingerDeriv_mul hneg1D (hφ₂ z),
      hneg2, hneg1, planarWirtingerDerivBar_const_mul, planarWirtingerDeriv_const_mul,
      planarWirtingerDerivBar_conj_fun, planarWirtingerDeriv_conj_fun,
      hdψ₂, hbφ₁, hbψ₁, hdφ₂]
    simp only [map_neg, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring

/-- **Reduction to `ℝ³` (`x⁴ = 0`)**: when `\Phi = \Psi`, the trace of both `weierstrassDz` and
`weierstrassDbar` vanishes identically, so `d x^4 = 0`. -/
theorem weierstrass_trace_eq_zero_of_selfDual (ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    Matrix.trace (weierstrassDz ψ₁ ψ₂ ψ₁ ψ₂ z) = 0 ∧
      Matrix.trace (weierstrassDbar ψ₁ ψ₂ ψ₁ ψ₂ z) = 0 := by
  simp only [Matrix.trace_fin_two, weierstrassDz, weierstrassDbar, Matrix.of_apply]
  constructor <;> ring

/-- **Phase invariance of the Weierstrass `1`-form**: under the pseudo-conformal spinor
transformation with arbitrary real phase `\alpha` and `t \neq 0`, the exponential phase factors
cancel out completely from both `weierstrassDz` and `weierstrassDbar`. -/
theorem weierstrassForms_pseudoConformalPhase (α : ℝ) (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ)
    {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    weierstrassDz (pseudoConformalPhi₁Phase α φ₁ t) (pseudoConformalPhi₂Phase α φ₂ t)
        (pseudoConformalPsi₁Phase α ψ₁ t) (pseudoConformalPsi₂Phase α ψ₂ t) z =
      weierstrassDz φ₁ φ₂ ψ₁ ψ₂ (z / (t : ℂ)) ∧
    weierstrassDbar (pseudoConformalPhi₁Phase α φ₁ t) (pseudoConformalPhi₂Phase α φ₂ t)
        (pseudoConformalPsi₁Phase α ψ₁ t) (pseudoConformalPsi₂Phase α ψ₂ t) z =
      weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ (z / (t : ℂ)) := by
  have _ := ht
  have h1 : Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) *
      Complex.exp (I * (α : ℂ) * z ^ 2 / (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : -I * (α : ℂ) * z ^ 2 / (t : ℂ) + I * (α : ℂ) * z ^ 2 / (t : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have h2 : Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) *
      Complex.exp (-I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : I * (α : ℂ) * conj z ^ 2 / (t : ℂ) +
        -I * (α : ℂ) * conj z ^ 2 / (t : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hc1 : conj (Complex.exp (-I * (α : ℂ) * conj z ^ 2 / (t : ℂ))) =
      Complex.exp (I * (α : ℂ) * z ^ 2 / (t : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_neg, conj_I, map_pow, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal]; ring
  have hc2 : conj (Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ))) =
      Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, conj_I, map_pow, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal]
  have hc3 : conj (Complex.exp (I * (α : ℂ) * z ^ 2 / (t : ℂ))) =
      Complex.exp (-I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, conj_I, map_pow, Complex.conj_ofReal]
  have hc4 : conj (Complex.exp (-I * (α : ℂ) * z ^ 2 / (t : ℂ))) =
      Complex.exp (I * (α : ℂ) * conj z ^ 2 / (t : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_neg, conj_I, map_pow, Complex.conj_ofReal]; ring
  constructor
  · ext j k
    fin_cases j <;> fin_cases k <;>
      simp only [weierstrassDz, pseudoConformalPhi₁Phase, pseudoConformalPhi₂Phase,
        pseudoConformalPsi₁Phase, pseudoConformalPsi₂Phase, Matrix.of_apply, map_mul,
        hc1, hc2]
    · linear_combination I * ψ₁ (z / ↑t) * conj (φ₂ (z / ↑t)) * h1
    · linear_combination -I * conj (ψ₂ (z / ↑t)) * conj (φ₂ (z / ↑t)) * h1
    · linear_combination I * ψ₁ (z / ↑t) * φ₁ (z / ↑t) * h1
    · linear_combination -I * conj (ψ₂ (z / ↑t)) * φ₁ (z / ↑t) * h1
  · ext j k
    fin_cases j <;> fin_cases k <;>
      simp only [weierstrassDbar, pseudoConformalPhi₁Phase, pseudoConformalPhi₂Phase,
        pseudoConformalPsi₁Phase, pseudoConformalPsi₂Phase, Matrix.of_apply, map_mul,
        hc3, hc4]
    · linear_combination I * ψ₂ (z / ↑t) * conj (φ₁ (z / ↑t)) * h2
    · linear_combination I * conj (ψ₁ (z / ↑t)) * conj (φ₁ (z / ↑t)) * h2
    · linear_combination -I * ψ₂ (z / ↑t) * φ₂ (z / ↑t) * h2
    · linear_combination -I * conj (ψ₁ (z / ↑t)) * φ₂ (z / ↑t) * h2

/-- **Pseudo-conformal scaling of Weierstrass surfaces**: if `S_0` is a differentiable Weierstrass
surface potential for stationary spinors `(\Phi, \Psi)`, then for every `t \neq 0`,
`S(z, t) = t \cdot S_0(z / t)` is a Weierstrass surface potential for the pseudo-conformally
transformed spinors `(\widetilde{\Phi}, \widetilde{\Psi})`. -/
theorem isWeierstrassSurface_pseudoConformalPhase (α : ℝ) {φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ}
    {S₀ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hS₀diff : ∀ j k : Fin 2, Differentiable ℝ (fun w ↦ S₀ w j k))
    (hS₀ : IsWeierstrassSurface φ₁ φ₂ ψ₁ ψ₂ S₀) {t : ℝ} (ht : t ≠ 0) :
    IsWeierstrassSurface
      (pseudoConformalPhi₁Phase α φ₁ t) (pseudoConformalPhi₂Phase α φ₂ t)
      (pseudoConformalPsi₁Phase α ψ₁ t) (pseudoConformalPsi₂Phase α ψ₂ t)
      (fun z ↦ (t : ℂ) • S₀ (z / (t : ℂ))) := by
  intro z j k
  obtain ⟨hDz, hDb⟩ := hS₀ (z / (t : ℂ)) j k
  obtain ⟨hformDz, hformDb⟩ := weierstrassForms_pseudoConformalPhase α φ₁ φ₂ ψ₁ ψ₂ ht z
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  constructor
  · change planarWirtingerDeriv (fun w ↦ (t : ℂ) * S₀ (w / (t : ℂ)) j k) z = _
    rw [planarWirtingerDeriv_const_mul,
      planarWirtingerDeriv_comp_div_real ht ((hS₀diff j k).differentiableAt),
      hDz, hformDz]
    field_simp [htC]
  · change planarWirtingerDerivBar (fun w ↦ (t : ℂ) * S₀ (w / (t : ℂ)) j k) z = _
    rw [planarWirtingerDerivBar_const_mul,
      planarWirtingerDerivBar_comp_div_real ht ((hS₀diff j k).differentiableAt),
      hDb, hformDb]
    field_simp [htC]

end Papers.arxiv_2505_12841
