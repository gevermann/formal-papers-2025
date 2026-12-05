module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2509_09568.CanonicalAnsatz
public import TauCeti.Geometry.Symplectic.StandardCompatible
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

/-!
# Symplectic Realization, Extended Darboux Space, and `v`-Dependent Realization Matrix

This module formalizes the first part of Section 4 ("Symplectic realizations and deformed partial
derivative") of `arXiv:2509.09568v1` under standard Lean axioms:

1. **Local `C^2` Jacobi identity and unified coordinates**: `canonicalBracket_jacobiAt` and unified
   `2N`-indexed coordinate accessors (`phaseCoord`, `phaseDir`, `phaseGrad`) on `PhaseSpace ι`.
2. **Extended `4N`-dimensional Darboux phase space**:
   `ExtPhaseSpace ι := PhaseSpace (Sum ι ι)`, canonical bracket `extBracket`, local `C^2` Jacobi
   identity `extBracket_jacobiAt`, and Bopp-shift projection `dc2nProj` satisfying
   `{\bar y^\mu, \bar \xi_\nu}_{ext} = \delta^\mu_\nu` and the lifting identities
   `{F ∘ dc2nProj, \xi_{\mathcal{N}}}_{ext} = \partial_{\mathcal{N}} F(dc2nProj z)`.
3. **Unified `2N` SdS Poisson tensor and realization matrix**: `sdsTheta`, `darbouxTheta0`,
`vDepGamma`, the factorization
   `\Gamma \Theta_0 \Gamma^T = \Theta_{SdS}`, the extended physical map `extVDepMap` and
   `extVDepCoord`, and the singular-limit analysis of `vDepGamma` as `(\alpha, \beta) \to (0, 0)`.

The intrinsic SdS Poisson bracket, deformed partial derivative `\bar\partial_{\mathcal{N}}`,
deformed Leibniz rule, and Poisson gauge theory identities of
Section 5 are formalized in `Papers.arxiv_2509_09568.PoissonGaugeTheory`.

## Main declarations

- `Papers.arxiv_2509_09568.canonicalBracket_jacobiAt`: local `C^2` Jacobi identity for
  `canonicalBracket`.
- `Papers.arxiv_2509_09568.phaseCoord`, `Papers.arxiv_2509_09568.phaseDir`,
  `Papers.arxiv_2509_09568.phaseGrad`: unified `2N`-component coordinates, directions, and
  Fréchet partial derivatives on `PhaseSpace ι`.
- `Papers.arxiv_2509_09568.ExtPhaseSpace`, `Papers.arxiv_2509_09568.extBracket`,
  `Papers.arxiv_2509_09568.dc2nProj`: `4N`-dimensional extended Darboux space, Poisson
  bracket, local `C^2` Jacobi identity `extBracket_jacobiAt`, and `2N`-dimensional Bopp-shift
  projection.
- `Papers.arxiv_2509_09568.sdsTheta`, `Papers.arxiv_2509_09568.darbouxTheta0`,
  `Papers.arxiv_2509_09568.vDepGamma`,
  `Papers.arxiv_2509_09568.vDepGamma_mul_darbouxTheta0_mul_transpose`: unified `2N` SdS Poisson
  tensor, canonical Darboux matrix, symplectic realization matrix `\Gamma`, and factorization
  `\Gamma \Theta_0 \Gamma^T = \Theta_{SdS}`.
- `Papers.arxiv_2509_09568.extVDepMap`, `Papers.arxiv_2509_09568.extVDepCoord`,
  `Papers.arxiv_2509_09568.tendsto_vDepGamma_alpha_zero_beta_zero`,
  `Papers.arxiv_2509_09568.tendsto_vDepGamma_diag_inr_inl`: lifted `v`-dependent map on
  `ExtPhaseSpace ι` and limit behavior of `\Gamma` near `(\alpha, \beta) = (0, 0)`.

## Source correspondence

- Section 4, Eq. (lines 1010–1017): `sdsTheta`, `sdsTheta_skew`.
- Section 4, Eqs., (lines 1028–1034): `ExtPhaseSpace`,
  `extBracket_extCoordYAll_extCoordXiAll`, `dc2nProj`, `extBracket_dc2nY_dc2nXi`.
- Section 4, Eqs., (lines 1041–1059): `vDepGamma`,
  `vDepGamma_mul_darbouxTheta0_mul_transpose`.
- Section 4, line 1067: `tendsto_sdsTheta_zero_zero`, `tendsto_vDepGamma_alpha_zero_beta_zero`,
  `tendsto_vDepGamma_diag_inr_inl`.

## Formalization Notes

- In Section 4, lines 1041–1053 (Eq. `\label{Gamma}`), the paper mixes contravariant `x^\mu, p^\mu`
  with covariant `p_\mu` across rows while writing lowered `(\alpha x_\nu + \beta p_\nu)` in
  the right column where `\partial / \partial y_{\ast \nu}` produces raised
  `(\alpha x^\nu + \beta p^\nu)`. Here `vDepGamma` formalizes the exact covariant Jacobian
  `\partial X_{\mathcal{M}} / \partial Y^{\mathcal{N}}` for `X = (x_\mu, p_\mu)` of
  Eq., matching `Γ \Theta_0 Γ^T = \Theta_{SdS}` identically.
- In Section 4, line 1067, the claim that `\Gamma \to I` as `\alpha \to 0` and `\beta \to 0`
  holds only as an iterated limit (`\alpha = 0` before `\beta \to 0`, proved in
  `tendsto_vDepGamma_alpha_zero_beta_zero`, up to metric factor `\eta` on the covariant position
  block); along `\alpha = \beta \to 0`, `-\alpha / \beta = -1 \ne 0`
  (`tendsto_vDepGamma_diag_inr_inl`).
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Local `C^2` Jacobi Identity, Extended `4N`-Darboux Space, and Bopp Shift -/

section LocalJacobi

private theorem symplecticForm_poissonBracket_jacobiAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω : TauCeti.SymplecticForm V) {f g k : V → ℝ} {z : V}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (hk : ContDiffAt ℝ 2 k z) :
    ω.poissonBracket f (ω.poissonBracket g k) z +
      ω.poissonBracket g (ω.poissonBracket k f) z +
      ω.poissonBracket k (ω.poissonBracket f g) z = 0 := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap ω.toBilinForm
  let invL : (V →L[ℝ] ℝ) →L[ℝ] V := B.inverse
  have hdiff : ∀ {u : V → ℝ}, ContDiffAt ℝ 2 u z →
      DifferentiableAt ℝ (ω.hamiltonianVectorField u) z := by
    intro u hu
    have hfun : ω.hamiltonianVectorField u = invL ∘ fderiv ℝ u := by
      funext y; exact ω.hamiltonianVectorField_def u y
    rw [hfun]
    exact invL.differentiableAt.comp z
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hXf : DifferentiableAt ℝ (ω.hamiltonianVectorField f) z := hdiff hf
  have hXg : DifferentiableAt ℝ (ω.hamiltonianVectorField g) z := hdiff hg
  have hXk : DifferentiableAt ℝ (ω.hamiltonianVectorField k) z := hdiff hk
  have hderiv : ∀ {u v : V → ℝ},
      DifferentiableAt ℝ (ω.hamiltonianVectorField u) z →
      DifferentiableAt ℝ (ω.hamiltonianVectorField v) z →
      ∀ w : V, fderiv ℝ (ω.poissonBracket u v) z w =
        ω (ω.hamiltonianVectorField u z) (fderiv ℝ (ω.hamiltonianVectorField v) z w) +
          ω (fderiv ℝ (ω.hamiltonianVectorField u) z w) (ω.hamiltonianVectorField v z) := by
    intro u v hXu hXv w
    have hpb : ω.poissonBracket u v =
        fun y ↦ (B (ω.hamiltonianVectorField u y)) (ω.hamiltonianVectorField v y) := by
      funext y
      rw [ω.poissonBracket_def]
      rfl
    have hc : HasFDerivAt (fun y ↦ B (ω.hamiltonianVectorField u y))
        (B.comp (fderiv ℝ (ω.hamiltonianVectorField u) z)) z :=
      B.hasFDerivAt.comp z hXu.hasFDerivAt
    have hclm := hc.clm_apply hXv.hasFDerivAt
    rw [hpb, hclm.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rfl
  have h1 : ω.poissonBracket f (ω.poissonBracket g k) z =
      -(ω (ω.hamiltonianVectorField g z)
          (fderiv ℝ (ω.hamiltonianVectorField k) z (ω.hamiltonianVectorField f z)) +
        ω (fderiv ℝ (ω.hamiltonianVectorField g) z (ω.hamiltonianVectorField f z))
          (ω.hamiltonianVectorField k z)) := by
    rw [ω.poissonBracket_eq_neg_fderiv, hderiv hXg hXk]
  have h2 : ω.poissonBracket g (ω.poissonBracket k f) z =
      -(ω (ω.hamiltonianVectorField k z)
          (fderiv ℝ (ω.hamiltonianVectorField f) z (ω.hamiltonianVectorField g z)) +
        ω (fderiv ℝ (ω.hamiltonianVectorField k) z (ω.hamiltonianVectorField g z))
          (ω.hamiltonianVectorField f z)) := by
    rw [ω.poissonBracket_eq_neg_fderiv, hderiv hXk hXf]
  have h3 : ω.poissonBracket k (ω.poissonBracket f g) z =
      -(ω (ω.hamiltonianVectorField f z)
          (fderiv ℝ (ω.hamiltonianVectorField g) z (ω.hamiltonianVectorField k z)) +
        ω (fderiv ℝ (ω.hamiltonianVectorField f) z (ω.hamiltonianVectorField k z))
          (ω.hamiltonianVectorField g z)) := by
    rw [ω.poissonBracket_eq_neg_fderiv, hderiv hXf hXg]
  have hs1 := ω.apply_fderiv_hamiltonianVectorField_add hf
    (ω.hamiltonianVectorField g z) (ω.hamiltonianVectorField k z)
  have hs2 := ω.apply_fderiv_hamiltonianVectorField_add hg
    (ω.hamiltonianVectorField k z) (ω.hamiltonianVectorField f z)
  have hs3 := ω.apply_fderiv_hamiltonianVectorField_add hk
    (ω.hamiltonianVectorField f z) (ω.hamiltonianVectorField g z)
  have hsym1 := ω.neg_eq (ω.hamiltonianVectorField g z)
    (fderiv ℝ (ω.hamiltonianVectorField k) z (ω.hamiltonianVectorField f z))
  have hsym1' := ω.neg_eq
    (fderiv ℝ (ω.hamiltonianVectorField g) z (ω.hamiltonianVectorField f z))
    (ω.hamiltonianVectorField k z)
  have hsym2 := ω.neg_eq (ω.hamiltonianVectorField k z)
    (fderiv ℝ (ω.hamiltonianVectorField f) z (ω.hamiltonianVectorField g z))
  have hsym2' := ω.neg_eq
    (fderiv ℝ (ω.hamiltonianVectorField k) z (ω.hamiltonianVectorField g z))
    (ω.hamiltonianVectorField f z)
  have hsym3 := ω.neg_eq (ω.hamiltonianVectorField f z)
    (fderiv ℝ (ω.hamiltonianVectorField g) z (ω.hamiltonianVectorField k z))
  have hsym3' := ω.neg_eq
    (fderiv ℝ (ω.hamiltonianVectorField f) z (ω.hamiltonianVectorField k z))
    (ω.hamiltonianVectorField g z)
  linarith

/-- Local `C^2` Jacobi identity for `canonicalBracket` at a single point `w : PhaseSpace ι`. -/
theorem canonicalBracket_jacobiAt {ι : Type*} [Fintype ι] {f g k : PhaseSpace ι → ℝ}
    {w : PhaseSpace ι} (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w)
    (hk : ContDiffAt ℝ 2 k w) :
    canonicalBracket f (canonicalBracket g k) w +
      canonicalBracket g (canonicalBracket k f) w +
      canonicalBracket k (canonicalBracket f g) w = 0 := by
  have hfn : ∀ F G : PhaseSpace ι → ℝ, canonicalBracket F G =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket F G :=
    fun F G ↦ funext (canonicalBracket_def F G)
  rw [hfn g k, hfn k f, hfn f g, canonicalBracket_def, canonicalBracket_def, canonicalBracket_def]
  exact symplecticForm_poissonBracket_jacobiAt
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)) hf hg hk

end LocalJacobi

section UnifiedCoordinates

variable {ι : Type*}

/-- Unified `2N`-component coordinate accessor on `PhaseSpace ι`, selecting `X.1 μ` on `inl μ` and
`X.2 μ` on `inr μ`. -/
def phaseCoord (M : Sum ι ι) (X : PhaseSpace ι) : ℝ :=
  Sum.elim (fun μ ↦ X.1 μ) (fun μ ↦ X.2 μ) M

theorem phaseCoord_def (M : Sum ι ι) (X : PhaseSpace ι) :
    phaseCoord M X = Sum.elim (fun μ ↦ X.1 μ) (fun μ ↦ X.2 μ) M := by
  rw [phaseCoord]

@[simp, grind =] theorem phaseCoord_inl (μ : ι) (X : PhaseSpace ι) :
    phaseCoord (Sum.inl μ) X = X.1 μ := by
  rw [phaseCoord_def]; rfl

@[simp, grind =] theorem phaseCoord_inr (μ : ι) (X : PhaseSpace ι) :
    phaseCoord (Sum.inr μ) X = X.2 μ := by
  rw [phaseCoord_def]; rfl

/-- Standard `x`-coordinate accessor `x_μ = phaseCoord (Sum.inl μ)` on `PhaseSpace ι`. -/
def coordX (μ : ι) (X : PhaseSpace ι) : ℝ := coordY μ X

theorem coordX_def (μ : ι) : coordX μ = fun X : PhaseSpace ι ↦ X.1 μ := by
  funext X; rw [coordX, coordY_apply]

@[grind =] theorem coordX_apply (μ : ι) (X : PhaseSpace ι) : coordX μ X = X.1 μ := by
  rw [coordX_def]

/-- Standard `p`-coordinate accessor `p_μ = phaseCoord (Sum.inr μ)` on `PhaseSpace ι`. -/
def coordP (μ : ι) (X : PhaseSpace ι) : ℝ := coordXi μ X

theorem coordP_def (μ : ι) : coordP μ = fun X : PhaseSpace ι ↦ X.2 μ := by
  funext X; rw [coordP, coordXi_apply]

@[grind =] theorem coordP_apply (μ : ι) (X : PhaseSpace ι) : coordP μ X = X.2 μ := by
  rw [coordP_def]

theorem phaseCoord_eq_coordY_inl (μ : ι) : phaseCoord (Sum.inl μ) = coordY (ι := ι) μ := by
  funext X; simp [coordY_apply]

theorem phaseCoord_eq_coordXi_inr (μ : ι) : phaseCoord (Sum.inr μ) = coordXi (ι := ι) μ := by
  funext X; simp [coordXi_apply]

/-- Smoothness of `phaseCoord M` on `PhaseSpace ι`. -/
@[fun_prop] theorem contDiff_phaseCoord [Fintype ι] (M : Sum ι ι) :
    ContDiff ℝ ⊤ (phaseCoord (ι := ι) M) := by
  cases M with
  | inl μ => rw [phaseCoord_eq_coordY_inl]; exact contDiff_coordY μ
  | inr μ => rw [phaseCoord_eq_coordXi_inr]; exact contDiff_coordXi μ

/-- Differentiability of `phaseCoord M` on `PhaseSpace ι`. -/
@[simp, fun_prop] theorem differentiableAt_phaseCoord [Finite ι] (M : Sum ι ι)
    (X : PhaseSpace ι) : DifferentiableAt ℝ (phaseCoord M) X := by
  cases M with
  | inl μ => rw [phaseCoord_eq_coordY_inl]; exact differentiableAt_coordY μ X
  | inr μ => rw [phaseCoord_eq_coordXi_inr]; exact differentiableAt_coordXi μ X

/-- Unified `2N`-component basis direction on `PhaseSpace ι`, selecting `dirY μ` on `inl μ` and
`dirXi μ` on `inr μ`. -/
noncomputable def phaseDir [DecidableEq ι] (M : Sum ι ι) : PhaseSpace ι :=
  Sum.elim dirY dirXi M

theorem phaseDir_def [DecidableEq ι] (M : Sum ι ι) :
    phaseDir M = Sum.elim dirY dirXi M := by
  rw [phaseDir]

@[simp, grind =] theorem phaseDir_inl [DecidableEq ι] (μ : ι) :
    phaseDir (Sum.inl μ) = dirY μ := by
  rw [phaseDir_def]; rfl

@[simp, grind =] theorem phaseDir_inr [DecidableEq ι] (μ : ι) :
    phaseDir (Sum.inr μ) = dirXi μ := by
  rw [phaseDir_def]; rfl

/-- Unified `2N`-component Fréchet partial derivative `\partial_{\mathcal{M}} f(X)` on
`PhaseSpace ι`. -/
noncomputable def phaseGrad [DecidableEq ι] (M : Sum ι ι) (f : PhaseSpace ι → ℝ)
    (X : PhaseSpace ι) : ℝ :=
  Sum.elim (fun μ ↦ partialY μ f X) (fun μ ↦ partialXi μ f X) M

theorem phaseGrad_def [DecidableEq ι] (M : Sum ι ι) (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    phaseGrad M f X = fderiv ℝ f X (phaseDir M) := by
  cases M with
  | inl μ => simp [phaseGrad, partialY_def]
  | inr μ => simp [phaseGrad, partialXi_def]

@[simp, grind =] theorem phaseGrad_inl [DecidableEq ι] (μ : ι) (f : PhaseSpace ι → ℝ)
    (X : PhaseSpace ι) : phaseGrad (Sum.inl μ) f X = partialY μ f X := by
  rw [phaseGrad_def, phaseDir_inl, partialY_def]

@[simp, grind =] theorem phaseGrad_inr [DecidableEq ι] (μ : ι) (f : PhaseSpace ι → ℝ)
    (X : PhaseSpace ι) : phaseGrad (Sum.inr μ) f X = partialXi μ f X := by
  rw [phaseGrad_def, phaseDir_inr, partialXi_def]

@[simp] theorem phaseGrad_phaseCoord [Finite ι] [DecidableEq ι] (M N : Sum ι ι)
    (X : PhaseSpace ι) : phaseGrad M (phaseCoord N) X = if N = M then 1 else 0 := by
  cases M with
  | inl μ =>
    cases N with
    | inl ν => simp [phaseCoord_eq_coordY_inl]
    | inr ν => simp [phaseCoord_eq_coordXi_inr]
  | inr μ =>
    cases N with
    | inl ν => simp [phaseCoord_eq_coordY_inl]
    | inr ν => simp [phaseCoord_eq_coordXi_inr]

theorem phaseGrad_congr_of_eventuallyEq [DecidableEq ι] {f f' : PhaseSpace ι → ℝ}
    {X : PhaseSpace ι} (h : f =ᶠ[nhds X] f') (M : Sum ι ι) :
    phaseGrad M f X = phaseGrad M f' X := by
  rw [phaseGrad_def, phaseGrad_def, h.fderiv_eq]

theorem phaseGrad_add [Finite ι] [DecidableEq ι] (M : Sum ι ι) {f g : PhaseSpace ι → ℝ}
    {X : PhaseSpace ι} (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) :
    phaseGrad M (fun X' ↦ f X' + g X') X = phaseGrad M f X + phaseGrad M g X := by
  have := Fintype.ofFinite ι
  simp [phaseGrad_def, fderiv_fun_add hf hg]

theorem phaseGrad_sub [Finite ι] [DecidableEq ι] (M : Sum ι ι) {f g : PhaseSpace ι → ℝ}
    {X : PhaseSpace ι} (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) :
    phaseGrad M (fun X' ↦ f X' - g X') X = phaseGrad M f X - phaseGrad M g X := by
  have := Fintype.ofFinite ι
  simp [phaseGrad_def, fderiv_fun_sub hf hg]

theorem phaseGrad_const_mul [Finite ι] [DecidableEq ι] (M : Sum ι ι) (c : ℝ)
    {f : PhaseSpace ι → ℝ} {X : PhaseSpace ι} (hf : DifferentiableAt ℝ f X) :
    phaseGrad M (fun X' ↦ c * f X') X = c * phaseGrad M f X := by
  have := Fintype.ofFinite ι
  simp [phaseGrad_def, fderiv_const_mul hf]

theorem phaseGrad_neg [Finite ι] [DecidableEq ι] (M : Sum ι ι) (f : PhaseSpace ι → ℝ)
    (X : PhaseSpace ι) : phaseGrad M (fun X' ↦ -f X') X = -phaseGrad M f X := by
  have := Fintype.ofFinite ι
  simp [phaseGrad_def]

theorem phaseGrad_mul [Finite ι] [DecidableEq ι] (M : Sum ι ι) {f g : PhaseSpace ι → ℝ}
    {X : PhaseSpace ι} (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) :
    phaseGrad M (fun X' ↦ f X' * g X') X = f X * phaseGrad M g X + g X * phaseGrad M f X := by
  have := Fintype.ofFinite ι
  simp [phaseGrad_def, fderiv_fun_mul hf hg]

theorem phaseGrad_comp [Fintype ι] [DecidableEq ι] (M : Sum ι ι)
    {f : PhaseSpace ι → ℝ} {φ : PhaseSpace ι → PhaseSpace ι} {w : PhaseSpace ι}
    (hf : DifferentiableAt ℝ f (φ w)) (hφ : DifferentiableAt ℝ φ w) :
    phaseGrad M (f ∘ φ) w =
      ∑ K : Sum ι ι, phaseGrad M (fun w' ↦ phaseCoord K (φ w')) w * phaseGrad K f (φ w) := by
  have hdecomp : ∀ u : PhaseSpace ι, u = ∑ K : Sum ι ι, phaseCoord K u • phaseDir K := by
    intro u
    rw [Fintype.sum_sum_type]
    ext ν <;> simp [Prod.fst_sum, Prod.snd_sum, WithLp.ofLp_sum, WithLp.ofLp_smul,
      dirY_fst, dirY_snd, dirXi_fst, dirXi_snd, Pi.single_apply]
  have hcomp : fderiv ℝ (f ∘ φ) w (phaseDir M) =
      (fderiv ℝ f (φ w)) (fderiv ℝ φ w (phaseDir M)) := by
    rw [fderiv_comp w hf hφ, ContinuousLinearMap.comp_apply]
  have hcoord : ∀ K : Sum ι ι,
      phaseCoord K (fderiv ℝ φ w (phaseDir M)) =
        phaseGrad M (fun w' ↦ phaseCoord K (φ w')) w := by
    intro K
    let pK : PhaseSpace ι →L[ℝ] ℝ := match K with
      | Sum.inl ν => (EuclideanSpace.proj ν).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
      | Sum.inr ν => (EuclideanSpace.proj ν).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    have hpK_eq : (fun w' ↦ phaseCoord K (φ w')) = pK ∘ φ := by
      funext w'; cases K <;> rfl
    have hfd : fderiv ℝ (pK ∘ φ) w = pK.comp (fderiv ℝ φ w) :=
      (pK.hasFDerivAt.comp w hφ.hasFDerivAt).fderiv
    rw [phaseGrad_def, hpK_eq, hfd, ContinuousLinearMap.comp_apply]
    cases K <;> rfl
  rw [phaseGrad_def, hcomp]
  conv_lhs => rw [hdecomp (fderiv ℝ φ w (phaseDir M))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [map_smul, smul_eq_mul, hcoord K, ← phaseGrad_def]

end UnifiedCoordinates

section ExtendedDarboux

variable {ι : Type*}

/-- Extended `4N`-dimensional Darboux phase space `PhaseSpace (Sum ι ι)`, carrying coordinates
`Y^{\mathcal{M}} = (y^\mu, y_{\ast \mu})` and `\xi_{\mathcal{N}} = (\xi_\nu, \xi_\ast^\nu)`. -/
abbrev ExtPhaseSpace (ι : Type*) := PhaseSpace (Sum ι ι)

/-- Extended Darboux coordinate `y^\mu(z) = z.1 (Sum.inl μ)`. -/
def extCoordY (μ : ι) (z : ExtPhaseSpace ι) : ℝ := coordY (Sum.inl μ) z

theorem extCoordY_def (μ : ι) : extCoordY (ι := ι) μ = coordY (Sum.inl μ) :=
  funext fun z ↦ by rw [extCoordY]

@[grind =] theorem extCoordY_apply (μ : ι) (z : ExtPhaseSpace ι) :
    extCoordY μ z = z.1 (Sum.inl μ) := by
  rw [extCoordY_def, coordY_apply]

/-- Extended Darboux coordinate `y_{\ast \mu}(z) = z.1 (Sum.inr μ)`. -/
def extCoordYStar (μ : ι) (z : ExtPhaseSpace ι) : ℝ := coordY (Sum.inr μ) z

theorem extCoordYStar_def (μ : ι) : extCoordYStar (ι := ι) μ = coordY (Sum.inr μ) :=
  funext fun z ↦ by rw [extCoordYStar]

@[grind =] theorem extCoordYStar_apply (μ : ι) (z : ExtPhaseSpace ι) :
    extCoordYStar μ z = z.1 (Sum.inr μ) := by
  rw [extCoordYStar_def, coordY_apply]

/-- Extended Darboux coordinate `\xi_\mu(z) = z.2 (Sum.inl μ)`. -/
def extCoordXi (μ : ι) (z : ExtPhaseSpace ι) : ℝ := coordXi (Sum.inl μ) z

theorem extCoordXi_def (μ : ι) : extCoordXi (ι := ι) μ = coordXi (Sum.inl μ) :=
  funext fun z ↦ by rw [extCoordXi]

@[grind =] theorem extCoordXi_apply (μ : ι) (z : ExtPhaseSpace ι) :
    extCoordXi μ z = z.2 (Sum.inl μ) := by
  rw [extCoordXi_def, coordXi_apply]

/-- Extended Darboux coordinate `\xi_\ast^\mu(z) = z.2 (Sum.inr μ)`. -/
def extCoordXiStar (μ : ι) (z : ExtPhaseSpace ι) : ℝ := coordXi (Sum.inr μ) z

theorem extCoordXiStar_def (μ : ι) : extCoordXiStar (ι := ι) μ = coordXi (Sum.inr μ) :=
  funext fun z ↦ by rw [extCoordXiStar]

@[grind =] theorem extCoordXiStar_apply (μ : ι) (z : ExtPhaseSpace ι) :
    extCoordXiStar μ z = z.2 (Sum.inr μ) := by
  rw [extCoordXiStar_def, coordXi_apply]

/-- Unified `2N`-indexed extended Darboux coordinate `Y^{\mathcal{M}}` on `ExtPhaseSpace ι`. -/
def extCoordYAll (M : Sum ι ι) (z : ExtPhaseSpace ι) : ℝ := coordY M z

theorem extCoordYAll_def (M : Sum ι ι) : extCoordYAll (ι := ι) M = coordY M :=
  funext fun z ↦ by rw [extCoordYAll]

@[grind =] theorem extCoordYAll_apply (M : Sum ι ι) (z : ExtPhaseSpace ι) :
    extCoordYAll M z = z.1 M := by
  rw [extCoordYAll_def, coordY_apply]

/-- Unified `2N`-indexed auxiliary Darboux coordinate `\xi_{\mathcal{N}}` on `ExtPhaseSpace ι`. -/
def extCoordXiAll (N : Sum ι ι) (z : ExtPhaseSpace ι) : ℝ := coordXi N z

theorem extCoordXiAll_def (N : Sum ι ι) : extCoordXiAll (ι := ι) N = coordXi N :=
  funext fun z ↦ by rw [extCoordXiAll]

@[grind =] theorem extCoordXiAll_apply (N : Sum ι ι) (z : ExtPhaseSpace ι) :
    extCoordXiAll N z = z.2 N := by
  rw [extCoordXiAll_def, coordXi_apply]

@[fun_prop] theorem contDiff_extCoordXiAll [Fintype ι] (N : Sum ι ι) :
    ContDiff ℝ ⊤ (extCoordXiAll (ι := ι) N) :=
  contDiff_coordXi N

@[simp, fun_prop] theorem differentiableAt_extCoordXiAll [Finite ι] (N : Sum ι ι)
    (z : ExtPhaseSpace ι) : DifferentiableAt ℝ (extCoordXiAll N) z :=
  differentiableAt_coordXi N z

/-- Bopp-shift canonical projection:
`\bar y^\mu = y^\mu - (1/2) \xi_\ast^\mu`, `\bar \xi_\mu = y_{\ast \mu} + (1/2) \xi_\mu`. -/
noncomputable def dc2nProj (z : ExtPhaseSpace ι) : PhaseSpace ι :=
  (WithLp.toLp 2 fun μ ↦ z.1 (Sum.inl μ) - (1 / 2 : ℝ) * z.2 (Sum.inr μ),
    WithLp.toLp 2 fun μ ↦ z.1 (Sum.inr μ) + (1 / 2 : ℝ) * z.2 (Sum.inl μ))

theorem dc2nProj_def (z : ExtPhaseSpace ι) :
    dc2nProj z =
      (WithLp.toLp 2 fun μ ↦ z.1 (Sum.inl μ) - (1 / 2 : ℝ) * z.2 (Sum.inr μ),
        WithLp.toLp 2 fun μ ↦ z.1 (Sum.inr μ) + (1 / 2 : ℝ) * z.2 (Sum.inl μ)) := by
  rw [dc2nProj]

@[simp, grind =] theorem dc2nProj_fst (z : ExtPhaseSpace ι) (μ : ι) :
    (dc2nProj z).1 μ = z.1 (Sum.inl μ) - (1 / 2 : ℝ) * z.2 (Sum.inr μ) := by
  rw [dc2nProj_def]

@[simp, grind =] theorem dc2nProj_snd (z : ExtPhaseSpace ι) (μ : ι) :
    (dc2nProj z).2 μ = z.1 (Sum.inr μ) + (1 / 2 : ℝ) * z.2 (Sum.inl μ) := by
  rw [dc2nProj_def]

/-- Reduced position coordinate `\bar y^\mu(z) = y^\mu - (1/2) \xi_\ast^\mu`. -/
noncomputable def dc2nY (μ : ι) (z : ExtPhaseSpace ι) : ℝ := coordY μ (dc2nProj z)

theorem dc2nY_def (μ : ι) : dc2nY (ι := ι) μ = coordY μ ∘ dc2nProj :=
  funext fun z ↦ by rw [dc2nY, Function.comp_apply]

@[grind =] theorem dc2nY_apply (μ : ι) (z : ExtPhaseSpace ι) :
    dc2nY μ z = extCoordY μ z - (1 / 2 : ℝ) * extCoordXiStar μ z := by
  simp [dc2nY_def, coordY_apply, extCoordY_apply, extCoordXiStar_apply]

/-- Reduced momentum coordinate `\bar \xi_\mu(z) = y_{\ast \mu} + (1/2) \xi_\mu`. -/
noncomputable def dc2nXi (μ : ι) (z : ExtPhaseSpace ι) : ℝ := coordXi μ (dc2nProj z)

theorem dc2nXi_def (μ : ι) : dc2nXi (ι := ι) μ = coordXi μ ∘ dc2nProj :=
  funext fun z ↦ by rw [dc2nXi, Function.comp_apply]

@[grind =] theorem dc2nXi_apply (μ : ι) (z : ExtPhaseSpace ι) :
    dc2nXi μ z = extCoordYStar μ z + (1 / 2 : ℝ) * extCoordXi μ z := by
  simp [dc2nXi_def, coordXi_apply, extCoordYStar_apply, extCoordXi_apply]

section DC2NLinear

private noncomputable def dc2nProjLM (ι : Type*) :
    ExtPhaseSpace ι →L[ℝ] PhaseSpace ι :=
  let f1 : ExtPhaseSpace ι →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun μ ↦
        (EuclideanSpace.proj (Sum.inl μ)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Sum ι ι)) (EuclideanSpace ℝ (Sum ι ι))) -
        (1 / 2 : ℝ) • ((EuclideanSpace.proj (Sum.inr μ)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Sum ι ι)) (EuclideanSpace ℝ (Sum ι ι)))))
  let f2 : ExtPhaseSpace ι →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun μ ↦
        (EuclideanSpace.proj (Sum.inr μ)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Sum ι ι)) (EuclideanSpace ℝ (Sum ι ι))) +
        (1 / 2 : ℝ) • ((EuclideanSpace.proj (Sum.inl μ)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Sum ι ι)) (EuclideanSpace ℝ (Sum ι ι)))))
  f1.prod f2

private theorem dc2nProjLM_apply (z : ExtPhaseSpace ι) :
    dc2nProjLM ι z = dc2nProj z := by
  ext μ <;> simp [dc2nProjLM, dc2nProj_fst, dc2nProj_snd, smul_eq_mul]

private noncomputable def dc2nSecLM (ι : Type*) :
    PhaseSpace ι →L[ℝ] ExtPhaseSpace ι :=
  let s1 : PhaseSpace ι →L[ℝ] EuclideanSpace ℝ (Sum ι ι) :=
    (EuclideanSpace.equiv (Sum ι ι) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun M ↦ match M with
        | Sum.inl μ => (EuclideanSpace.proj μ).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
        | Sum.inr μ => (EuclideanSpace.proj μ).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)))
  s1.prod 0

private theorem dc2nProjLM_comp_dc2nSecLM (w : PhaseSpace ι) :
    dc2nProjLM ι (dc2nSecLM ι w) = w := by
  ext μ <;> simp [dc2nProjLM, dc2nSecLM]

@[fun_prop] theorem contDiff_dc2nProj [Fintype ι] : ContDiff ℝ ⊤ (dc2nProj (ι := ι)) := by
  have h : (dc2nProj (ι := ι)) = dc2nProjLM ι := funext fun z ↦ (dc2nProjLM_apply z).symm
  rw [h]
  exact (dc2nProjLM ι).contDiff

@[simp, fun_prop] theorem differentiableAt_dc2nProj [Finite ι] (z : ExtPhaseSpace ι) :
    DifferentiableAt ℝ (dc2nProj (ι := ι)) z := by
  have := Fintype.ofFinite ι
  exact contDiff_dc2nProj.differentiable (by simp) z

private theorem fderiv_comp_dc2nProj [Finite ι] (F : PhaseSpace ι → ℝ) (z : ExtPhaseSpace ι) :
    fderiv ℝ (F ∘ dc2nProj) z = (fderiv ℝ F (dc2nProj z)).comp (dc2nProjLM ι) := by
  have := Fintype.ofFinite ι
  have hfun : F ∘ dc2nProj = F ∘ dc2nProjLM ι := by
    funext z'; exact congrArg F (dc2nProjLM_apply z').symm
  rw [hfun]
  by_cases hF : DifferentiableAt ℝ F (dc2nProj z)
  · rw [← dc2nProjLM_apply z]
    exact (hF.hasFDerivAt.comp z (dc2nProjLM ι).hasFDerivAt).fderiv
  · have hcomp : ¬ DifferentiableAt ℝ (F ∘ dc2nProjLM ι) z := by
      intro hc
      let s : PhaseSpace ι → ExtPhaseSpace ι := fun w ↦ z + dc2nSecLM ι (w - dc2nProj z)
      have hs : DifferentiableAt ℝ s (dc2nProj z) :=
        (differentiableAt_const z).add
          ((dc2nSecLM ι).differentiableAt.comp _ (differentiableAt_id.sub_const _))
      have hsz : s (dc2nProj z) = z := by simp [s]
      have hc' : DifferentiableAt ℝ (F ∘ dc2nProjLM ι) (s (dc2nProj z)) := by
        rwa [hsz]
      have hsec : (F ∘ dc2nProjLM ι) ∘ s = F := by
        funext w
        change F (dc2nProjLM ι (z + dc2nSecLM ι (w - dc2nProj z))) = F w
        rw [map_add, dc2nProjLM_comp_dc2nSecLM, dc2nProjLM_apply, add_sub_cancel]
      exact hF (hsec ▸ hc'.comp (dc2nProj z) hs)
    rw [fderiv_zero_of_not_differentiableAt hcomp, fderiv_zero_of_not_differentiableAt hF]
    ext v <;> simp

end DC2NLinear

section DC2NPartials

variable [Finite ι] [DecidableEq ι]

private theorem partialY_inl_comp_dc2nProj (F : PhaseSpace ι → ℝ) (μ : ι) (z : ExtPhaseSpace ι) :
    partialY (Sum.inl μ) (F ∘ dc2nProj) z = partialY μ F (dc2nProj z) := by
  have := Fintype.ofFinite ι
  have hd : dc2nProjLM ι (dirY (Sum.inl μ)) = dirY μ := by
    rw [dc2nProjLM_apply]
    ext ν <;> simp [dc2nProj_fst, dc2nProj_snd, dirY_fst, dirY_snd]
  rw [partialY_def, fderiv_comp_dc2nProj, ContinuousLinearMap.comp_apply, hd, ← partialY_def]

private theorem partialY_inr_comp_dc2nProj (F : PhaseSpace ι → ℝ) (μ : ι) (z : ExtPhaseSpace ι) :
    partialY (Sum.inr μ) (F ∘ dc2nProj) z = partialXi μ F (dc2nProj z) := by
  have := Fintype.ofFinite ι
  have hd : dc2nProjLM ι (dirY (Sum.inr μ)) = dirXi μ := by
    rw [dc2nProjLM_apply]
    ext ν <;> simp [dc2nProj_fst, dc2nProj_snd, dirY_fst, dirY_snd, dirXi_fst, dirXi_snd]
  rw [partialY_def, fderiv_comp_dc2nProj, ContinuousLinearMap.comp_apply, hd, ← partialXi_def]

private theorem partialXi_inl_comp_dc2nProj (F : PhaseSpace ι → ℝ) (μ : ι) (z : ExtPhaseSpace ι) :
    partialXi (Sum.inl μ) (F ∘ dc2nProj) z = (1 / 2 : ℝ) * partialXi μ F (dc2nProj z) := by
  have := Fintype.ofFinite ι
  have hd : dc2nProjLM ι (dirXi (Sum.inl μ)) = (1 / 2 : ℝ) • dirXi μ := by
    rw [dc2nProjLM_apply]
    ext ν <;> simp [dc2nProj_fst, dc2nProj_snd, dirXi_fst, dirXi_snd]
  rw [partialXi_def, fderiv_comp_dc2nProj, ContinuousLinearMap.comp_apply, hd, map_smul,
    smul_eq_mul, ← partialXi_def]

private theorem partialXi_inr_comp_dc2nProj (F : PhaseSpace ι → ℝ) (μ : ι) (z : ExtPhaseSpace ι) :
    partialXi (Sum.inr μ) (F ∘ dc2nProj) z = -(1 / 2 : ℝ) * partialY μ F (dc2nProj z) := by
  have := Fintype.ofFinite ι
  have hd : dc2nProjLM ι (dirXi (Sum.inr μ)) = (-(1 / 2 : ℝ)) • dirY μ := by
    rw [dc2nProjLM_apply]
    ext ν <;> simp [dc2nProj_fst, dc2nProj_snd, dirY_fst, dirY_snd, dirXi_fst, dirXi_snd]
  rw [partialXi_def, fderiv_comp_dc2nProj, ContinuousLinearMap.comp_apply, hd, map_smul,
    smul_eq_mul, ← partialY_def]

end DC2NPartials

variable [Fintype ι]

/-- Extended `4N`-dimensional Darboux Poisson bracket on `ExtPhaseSpace ι`, inherited from
`TauCeti.stdSymplecticForm`. -/
noncomputable def extBracket (F G : ExtPhaseSpace ι → ℝ) (z : ExtPhaseSpace ι) : ℝ :=
  canonicalBracket F G z

theorem extBracket_def (F G : ExtPhaseSpace ι → ℝ) (z : ExtPhaseSpace ι) :
    extBracket F G z = canonicalBracket F G z := by
  rw [extBracket]

theorem extBracket_eq_sum [DecidableEq ι] (F G : ExtPhaseSpace ι → ℝ) (z : ExtPhaseSpace ι) :
    extBracket F G z =
      ∑ M : Sum ι ι, (partialY M F z * partialXi M G z - partialXi M F z * partialY M G z) :=
  canonicalBracket_eq_sum F G z

theorem extBracket_symm (F G : ExtPhaseSpace ι → ℝ) (z : ExtPhaseSpace ι) :
    extBracket F G z = -extBracket G F z :=
  canonicalBracket_symm F G z

@[simp] theorem extBracket_self (F : ExtPhaseSpace ι → ℝ) (z : ExtPhaseSpace ι) :
    extBracket F F z = 0 :=
  canonicalBracket_self F z

theorem extBracket_congr_of_eventuallyEq {F F' G G' : ExtPhaseSpace ι → ℝ}
    {z : ExtPhaseSpace ι} (hF : F =ᶠ[nhds z] F') (hG : G =ᶠ[nhds z] G') :
    extBracket F G z = extBracket F' G' z := by
  simp only [extBracket_def, canonicalBracket_def, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hF,
    TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hG]

theorem extBracket_sub_right (F : ExtPhaseSpace ι → ℝ) {G H : ExtPhaseSpace ι → ℝ}
    {z : ExtPhaseSpace ι} (hG : DifferentiableAt ℝ G z) (hH : DifferentiableAt ℝ H z) :
    extBracket F (fun z' ↦ G z' - H z') z = extBracket F G z - extBracket F H z :=
  canonicalBracket_sub_right F hG hH

theorem extBracket_leibniz (F : ExtPhaseSpace ι → ℝ) {G H : ExtPhaseSpace ι → ℝ}
    {z : ExtPhaseSpace ι} (hG : DifferentiableAt ℝ G z) (hH : DifferentiableAt ℝ H z) :
    extBracket F (fun z' ↦ G z' * H z') z =
      G z * extBracket F H z + H z * extBracket F G z :=
  canonicalBracket_leibniz F hG hH

/-- Global `C^2` Jacobi identity for `extBracket` on `ExtPhaseSpace ι`. -/
theorem extBracket_jacobi {f g k : ExtPhaseSpace ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k) (z : ExtPhaseSpace ι) :
    extBracket f (extBracket g k) z +
      extBracket g (extBracket k f) z +
      extBracket k (extBracket f g) z = 0 :=
  canonicalBracket_jacobi hf hg hk z

/-- Local `C^2` Jacobi identity for `extBracket` at a single point `z : ExtPhaseSpace ι`. -/
theorem extBracket_jacobiAt {f g k : ExtPhaseSpace ι → ℝ} {z : ExtPhaseSpace ι}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (hk : ContDiffAt ℝ 2 k z) :
    extBracket f (extBracket g k) z +
      extBracket g (extBracket k f) z +
      extBracket k (extBracket f g) z = 0 :=
  canonicalBracket_jacobiAt hf hg hk

/-- Extended Darboux relation `{Y^{\mathcal{M}}, Y^{\mathcal{N}}}_{ext} = 0`. -/
@[simp] theorem extBracket_extCoordYAll_extCoordYAll (M N : Sum ι ι) (z : ExtPhaseSpace ι) :
    extBracket (extCoordYAll M) (extCoordYAll N) z = 0 :=
  canonicalBracket_coordY_coordY M N z

/-- Extended Darboux relation
`{Y^{\mathcal{M}}, \xi_{\mathcal{N}}}_{ext} = \delta^{\mathcal{M}}_{\mathcal{N}}`. -/
@[simp] theorem extBracket_extCoordYAll_extCoordXiAll [DecidableEq ι] (M N : Sum ι ι)
    (z : ExtPhaseSpace ι) :
    extBracket (extCoordYAll M) (extCoordXiAll N) z = if M = N then 1 else 0 :=
  canonicalBracket_coordY_coordXi M N z

/-- Extended Darboux relation `{\xi_{\mathcal{M}}, \xi_{\mathcal{N}}}_{ext} = 0`. -/
@[simp] theorem extBracket_extCoordXiAll_extCoordXiAll (M N : Sum ι ι) (z : ExtPhaseSpace ι) :
    extBracket (extCoordXiAll M) (extCoordXiAll N) z = 0 :=
  canonicalBracket_coordXi_coordXi M N z

/-- The Bopp-shift projection `dc2nProj` is a Poisson morphism from `(ExtPhaseSpace ι, extBracket)`
to `(PhaseSpace ι, canonicalBracket)`. -/
theorem extBracket_comp_dc2nProj (F G : PhaseSpace ι → ℝ) (z : ExtPhaseSpace ι) :
    extBracket (F ∘ dc2nProj) (G ∘ dc2nProj) z = canonicalBracket F G (dc2nProj z) := by
  classical
  rw [extBracket_eq_sum, Fintype.sum_sum_type, canonicalBracket_eq_sum]
  simp only [partialY_inl_comp_dc2nProj, partialY_inr_comp_dc2nProj,
    partialXi_inl_comp_dc2nProj, partialXi_inr_comp_dc2nProj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Reduced Darboux relation `{\bar y^\mu, \bar y^\nu}_{ext} = 0`. -/
@[simp] theorem extBracket_dc2nY_dc2nY (μ ν : ι) (z : ExtPhaseSpace ι) :
    extBracket (dc2nY μ) (dc2nY ν) z = 0 := by
  simp only [dc2nY_def, extBracket_comp_dc2nProj, canonicalBracket_coordY_coordY]

/-- Reduced Darboux relation `{\bar y^\mu, \bar \xi_\nu}_{ext} = \delta^\mu_\nu`. -/
@[simp] theorem extBracket_dc2nY_dc2nXi [DecidableEq ι] (μ ν : ι) (z : ExtPhaseSpace ι) :
    extBracket (dc2nY μ) (dc2nXi ν) z = if μ = ν then 1 else 0 := by
  simp only [dc2nY_def, dc2nXi_def, extBracket_comp_dc2nProj, canonicalBracket_coordY_coordXi]

/-- Reduced Darboux relation `{\bar \xi_\mu, \bar \xi_\nu}_{ext} = 0`. -/
@[simp] theorem extBracket_dc2nXi_dc2nXi (μ ν : ι) (z : ExtPhaseSpace ι) :
    extBracket (dc2nXi μ) (dc2nXi ν) z = 0 := by
  simp only [dc2nXi_def, extBracket_comp_dc2nProj, canonicalBracket_coordXi_coordXi]

/-- Lifting identity `{F \circ dc2nProj, \xi_\nu}_{ext} = \partial F / \partial \bar y^\nu`. -/
theorem extBracket_comp_dc2nProj_extCoordXi [DecidableEq ι] (F : PhaseSpace ι → ℝ) (ν : ι)
    (z : ExtPhaseSpace ι) :
    extBracket (F ∘ dc2nProj) (extCoordXi ν) z = partialY ν F (dc2nProj z) := by
  rw [extBracket_eq_sum, extCoordXi_def]
  have hterm : ∀ M : Sum ι ι,
      (partialY M (F ∘ dc2nProj) z * partialXi M (coordXi (Sum.inl ν)) z -
        partialXi M (F ∘ dc2nProj) z * partialY M (coordXi (Sum.inl ν)) z) =
        if M = Sum.inl ν then partialY (Sum.inl ν) (F ∘ dc2nProj) z else 0 := fun M ↦ by
    simp only [partialXi_coordXi, partialY_coordXi, mul_zero, sub_zero]
    by_cases h : Sum.inl ν = M
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, partialY_inl_comp_dc2nProj]

/-- Lifting identity
`{F \circ dc2nProj, \xi_\ast^\nu}_{ext} = \partial F / \partial \bar \xi_\nu`. -/
theorem extBracket_comp_dc2nProj_extCoordXiStar [DecidableEq ι] (F : PhaseSpace ι → ℝ) (ν : ι)
    (z : ExtPhaseSpace ι) :
    extBracket (F ∘ dc2nProj) (extCoordXiStar ν) z = partialXi ν F (dc2nProj z) := by
  rw [extBracket_eq_sum, extCoordXiStar_def]
  have hterm : ∀ M : Sum ι ι,
      (partialY M (F ∘ dc2nProj) z * partialXi M (coordXi (Sum.inr ν)) z -
        partialXi M (F ∘ dc2nProj) z * partialY M (coordXi (Sum.inr ν)) z) =
        if M = Sum.inr ν then partialY (Sum.inr ν) (F ∘ dc2nProj) z else 0 := fun M ↦ by
    simp only [partialXi_coordXi, partialY_coordXi, mul_zero, sub_zero]
    by_cases h : Sum.inr ν = M
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, partialY_inr_comp_dc2nProj]

/-- Unified lifting identity `{F \circ dc2nProj, \xi_{\mathcal{N}}}_{ext} =
\partial_{\mathcal{N}} F(dc2nProj z)`. -/
theorem extBracket_comp_dc2nProj_extCoordXiAll [DecidableEq ι] (F : PhaseSpace ι → ℝ)
    (N : Sum ι ι) (z : ExtPhaseSpace ι) :
    extBracket (F ∘ dc2nProj) (extCoordXiAll N) z = phaseGrad N F (dc2nProj z) := by
  cases N with
  | inl ν => exact extBracket_comp_dc2nProj_extCoordXi F ν z
  | inr ν => exact extBracket_comp_dc2nProj_extCoordXiStar F ν z

end ExtendedDarboux

/-! ### 2. Unified `2N` SdS Tensor `\Theta_{SdS}` and Symplectic Realization Matrix `\Gamma` -/

section SymplecticRealizationMatrix

variable {ι : Type*}

/-- Unified `2N`-by-`2N` Snyder-de Sitter Poisson tensor `\Theta^{\mathcal{M}\mathcal{N}}_{SdS}`
on covariant phase-space coordinates `(x_\mu, p_\mu)`. -/
def sdsTheta (η : Matrix ι ι ℝ) (α β : ℝ) (xCov pCov : EuclideanSpace ℝ ι) :
    Matrix (Sum ι ι) (Sum ι ι) ℝ
  | Sum.inl μ, Sum.inl ν => β ^ 2 * (xCov μ * pCov ν - xCov ν * pCov μ)
  | Sum.inl μ, Sum.inr ν =>
      η μ ν + α ^ 2 * xCov μ * xCov ν + β ^ 2 * pCov μ * pCov ν + 2 * α * β * pCov μ * xCov ν
  | Sum.inr μ, Sum.inl ν =>
      -(η μ ν + α ^ 2 * xCov ν * xCov μ + β ^ 2 * pCov ν * pCov μ + 2 * α * β * pCov ν * xCov μ)
  | Sum.inr μ, Sum.inr ν => α ^ 2 * (xCov μ * pCov ν - xCov ν * pCov μ)

theorem sdsTheta_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCov pCov : EuclideanSpace ℝ ι) :
    sdsTheta η α β xCov pCov = fun M N ↦ match M, N with
      | Sum.inl μ, Sum.inl ν => β ^ 2 * (xCov μ * pCov ν - xCov ν * pCov μ)
      | Sum.inl μ, Sum.inr ν =>
          η μ ν + α ^ 2 * xCov μ * xCov ν + β ^ 2 * pCov μ * pCov ν + 2 * α * β * pCov μ * xCov ν
      | Sum.inr μ, Sum.inl ν =>
          -(η μ ν + α ^ 2 * xCov ν * xCov μ + β ^ 2 * pCov ν * pCov μ +
            2 * α * β * pCov ν * xCov μ)
      | Sum.inr μ, Sum.inr ν => α ^ 2 * (xCov μ * pCov ν - xCov ν * pCov μ) := by
  ext M N; cases M <;> cases N <;> rfl

@[simp, grind =] theorem sdsTheta_inl_inl (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ ν : ι) :
    sdsTheta η α β xCov pCov (Sum.inl μ) (Sum.inl ν) =
      β ^ 2 * (xCov μ * pCov ν - xCov ν * pCov μ) := by
  rw [sdsTheta_def]

@[simp, grind =] theorem sdsTheta_inl_inr (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ ν : ι) :
    sdsTheta η α β xCov pCov (Sum.inl μ) (Sum.inr ν) =
      η μ ν + α ^ 2 * xCov μ * xCov ν + β ^ 2 * pCov μ * pCov ν +
        2 * α * β * pCov μ * xCov ν := by
  rw [sdsTheta_def]

@[simp, grind =] theorem sdsTheta_inr_inl (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ ν : ι) :
    sdsTheta η α β xCov pCov (Sum.inr μ) (Sum.inl ν) =
      -(η μ ν + α ^ 2 * xCov ν * xCov μ + β ^ 2 * pCov ν * pCov μ +
        2 * α * β * pCov ν * xCov μ) := by
  rw [sdsTheta_def]

@[simp, grind =] theorem sdsTheta_inr_inr (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ ν : ι) :
    sdsTheta η α β xCov pCov (Sum.inr μ) (Sum.inr ν) =
      α ^ 2 * (xCov μ * pCov ν - xCov ν * pCov μ) := by
  rw [sdsTheta_def]

/-- Canonical Darboux Poisson matrix `\Theta_0^{\mathcal{K}\mathcal{L}} = [[0, I], [-I, 0]]` on
contravariant-covariant Darboux coordinates `(\bar y^\mu, \bar \xi_\mu)`. -/
def darbouxTheta0 [DecidableEq ι] : Matrix (Sum ι ι) (Sum ι ι) ℝ
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl μ, Sum.inr ν => if μ = ν then 1 else 0
  | Sum.inr μ, Sum.inl ν => -(if μ = ν then 1 else 0)
  | Sum.inr _, Sum.inr _ => 0

theorem darbouxTheta0_def [DecidableEq ι] :
    darbouxTheta0 (ι := ι) = fun M N ↦ match M, N with
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inl μ, Sum.inr ν => if μ = ν then 1 else 0
      | Sum.inr μ, Sum.inl ν => -(if μ = ν then 1 else 0)
      | Sum.inr _, Sum.inr _ => 0 := by
  ext M N; cases M <;> cases N <;> rfl

@[simp, grind =] theorem darbouxTheta0_inl_inl [DecidableEq ι] (μ ν : ι) :
    darbouxTheta0 (Sum.inl μ) (Sum.inl ν) = 0 := by
  rw [darbouxTheta0_def]

@[simp, grind =] theorem darbouxTheta0_inl_inr [DecidableEq ι] (μ ν : ι) :
    darbouxTheta0 (Sum.inl μ) (Sum.inr ν) = if μ = ν then 1 else 0 := by
  rw [darbouxTheta0_def]

@[simp, grind =] theorem darbouxTheta0_inr_inl [DecidableEq ι] (μ ν : ι) :
    darbouxTheta0 (Sum.inr μ) (Sum.inl ν) = -(if μ = ν then 1 else 0) := by
  rw [darbouxTheta0_def]

@[simp, grind =] theorem darbouxTheta0_inr_inr [DecidableEq ι] (μ ν : ι) :
    darbouxTheta0 (Sum.inr μ) (Sum.inr ν) = 0 := by
  rw [darbouxTheta0_def]

/-- Canonical covariant Darboux Poisson matrix `[[0, \eta], [-\eta, 0]]` on lowered coordinates
`(\bar y_\mu, \bar \xi_\mu)`. -/
def canonicalTheta0 (η : Matrix ι ι ℝ) : Matrix (Sum ι ι) (Sum ι ι) ℝ
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl μ, Sum.inr ν => η μ ν
  | Sum.inr μ, Sum.inl ν => -η μ ν
  | Sum.inr _, Sum.inr _ => 0

theorem canonicalTheta0_def (η : Matrix ι ι ℝ) :
    canonicalTheta0 η = fun M N ↦ match M, N with
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inl μ, Sum.inr ν => η μ ν
      | Sum.inr μ, Sum.inl ν => -η μ ν
      | Sum.inr _, Sum.inr _ => 0 := by
  ext M N; cases M <;> cases N <;> rfl

@[simp, grind =] theorem canonicalTheta0_inl_inl (η : Matrix ι ι ℝ) (μ ν : ι) :
    canonicalTheta0 η (Sum.inl μ) (Sum.inl ν) = 0 := by rw [canonicalTheta0_def]

@[simp, grind =] theorem canonicalTheta0_inl_inr (η : Matrix ι ι ℝ) (μ ν : ι) :
    canonicalTheta0 η (Sum.inl μ) (Sum.inr ν) = η μ ν := by rw [canonicalTheta0_def]

@[simp, grind =] theorem canonicalTheta0_inr_inl (η : Matrix ι ι ℝ) (μ ν : ι) :
    canonicalTheta0 η (Sum.inr μ) (Sum.inl ν) = -η μ ν := by rw [canonicalTheta0_def]

@[simp, grind =] theorem canonicalTheta0_inr_inr (η : Matrix ι ι ℝ) (μ ν : ι) :
    canonicalTheta0 η (Sum.inr μ) (Sum.inr ν) = 0 := by rw [canonicalTheta0_def]

@[simp] theorem sdsTheta_zero_zero (η : Matrix ι ι ℝ) (xCov pCov : EuclideanSpace ℝ ι) :
    sdsTheta η 0 0 xCov pCov = canonicalTheta0 η := by
  ext M N; cases M <;> cases N <;> simp

/-- Joint limit `\lim_{(\alpha, \beta) \to (0, 0)} \Theta_{SdS} = \Theta_0` on fixed physical
coordinates `(xCov, pCov)` (line 1067). -/
theorem tendsto_sdsTheta_zero_zero (η : Matrix ι ι ℝ) (xCov pCov : EuclideanSpace ℝ ι)
    (M N : Sum ι ι) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ sdsTheta η p.1 p.2 xCov pCov M N) (𝓝 (0, 0))
      (𝓝 (canonicalTheta0 η M N)) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ sdsTheta η p.1 p.2 xCov pCov M N) := by
    cases M <;> cases N <;> simp only [sdsTheta_inl_inl, sdsTheta_inl_inr, sdsTheta_inr_inl,
      sdsTheta_inr_inr] <;> fun_prop
  simpa using hcont.tendsto (0, 0)

variable [Fintype ι]

/-- Antisymmetry `\Theta^{\mathcal{M}\mathcal{N}}_{SdS} = -\Theta^{\mathcal{N}\mathcal{M}}_{SdS}`
under `IsMinkowskiMetric \eta`. -/
theorem sdsTheta_skew [DecidableEq ι] {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    (α β : ℝ) (xCov pCov : EuclideanSpace ℝ ι) (M N : Sum ι ι) :
    sdsTheta η α β xCov pCov M N = -sdsTheta η α β xCov pCov N M := by
  cases M with
  | inl μ =>
    cases N with
    | inl ν => simp; ring
    | inr ν => simp [hη.apply_symm μ ν]
  | inr μ =>
    cases N with
    | inl ν => simp [hη.apply_symm μ ν]
    | inr ν => simp; ring

/-- Symplectic realization Jacobian matrix `\Gamma^{\mathcal{M}}_{\mathcal{N}}(X)`
(`= \partial X_{\mathcal{M}} / \partial Y^{\mathcal{N}}`) of the `v`-dependent Snyder-de Sitter
realization, mapping `Y^{\mathcal{N}} = (y^\nu, y_{\ast \nu})` to covariant
physical coordinates `X_{\mathcal{M}} = (x_\mu, p_\mu)`. -/
noncomputable def vDepGamma [DecidableEq ι] (η : Matrix ι ι ℝ) (α β : ℝ)
    (X : PhaseSpace ι) : Matrix (Sum ι ι) (Sum ι ι) ℝ :=
  let u := α • X.1 + β • X.2
  let R := Real.sqrt (1 + minkowskiNormSq η u)
  let uCon := raiseVec η u
  fun M N ↦ match M, N with
    | Sum.inl μ, Sum.inl ν => η μ ν / R
    | Sum.inl μ, Sum.inr ν => -β * X.1 μ * uCon ν * R
    | Sum.inr μ, Sum.inl ν => -(α / β) * η μ ν / R
    | Sum.inr μ, Sum.inr ν =>
        ((if μ = ν then 1 else 0) + (2 * α * X.1 μ + β * X.2 μ) * uCon ν) * R

theorem vDepGamma_def [DecidableEq ι] (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) :
    vDepGamma η α β X =
      let u := α • X.1 + β • X.2
      let R := Real.sqrt (1 + minkowskiNormSq η u)
      let uCon := raiseVec η u
      fun M N ↦ match M, N with
        | Sum.inl μ, Sum.inl ν => η μ ν / R
        | Sum.inl μ, Sum.inr ν => -β * X.1 μ * uCon ν * R
        | Sum.inr μ, Sum.inl ν => -(α / β) * η μ ν / R
        | Sum.inr μ, Sum.inr ν =>
            ((if μ = ν then 1 else 0) + (2 * α * X.1 μ + β * X.2 μ) * uCon ν) * R := by
  ext M N; cases M <;> cases N <;> rfl

@[simp, grind =] theorem vDepGamma_inl_inl [DecidableEq ι] (η : Matrix ι ι ℝ) (α β : ℝ)
    (X : PhaseSpace ι) (μ ν : ι) :
    vDepGamma η α β X (Sum.inl μ) (Sum.inl ν) =
      η μ ν / Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) := by
  rw [vDepGamma_def]

@[simp, grind =] theorem vDepGamma_inl_inr [DecidableEq ι] (η : Matrix ι ι ℝ) (α β : ℝ)
    (X : PhaseSpace ι) (μ ν : ι) :
    vDepGamma η α β X (Sum.inl μ) (Sum.inr ν) =
      -β * X.1 μ * raiseVec η (α • X.1 + β • X.2) ν *
        Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) := by
  rw [vDepGamma_def]

@[simp, grind =] theorem vDepGamma_inr_inl [DecidableEq ι] (η : Matrix ι ι ℝ) (α β : ℝ)
    (X : PhaseSpace ι) (μ ν : ι) :
    vDepGamma η α β X (Sum.inr μ) (Sum.inl ν) =
      -(α / β) * η μ ν / Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) := by
  rw [vDepGamma_def]

@[simp, grind =] theorem vDepGamma_inr_inr [DecidableEq ι] (η : Matrix ι ι ℝ) (α β : ℝ)
    (X : PhaseSpace ι) (μ ν : ι) :
    vDepGamma η α β X (Sum.inr μ) (Sum.inr ν) =
      ((if μ = ν then 1 else 0) +
        (2 * α * X.1 μ + β * X.2 μ) * raiseVec η (α • X.1 + β • X.2) ν) *
        Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) := by
  rw [vDepGamma_def]

/-- Symplectic realization factorization `\Gamma \Theta_0 \Gamma^T = \Theta_{SdS}`, valid on `0
< 1 + (\alpha x + \beta p)^2` whenever `\beta \ne 0` and
`IsMinkowskiMetric \eta`. -/
theorem vDepGamma_mul_darbouxTheta0_mul_transpose [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0) (X : PhaseSpace ι)
    (hdom : 0 < 1 + minkowskiNormSq η (α • X.1 + β • X.2)) :
    vDepGamma η α β X * darbouxTheta0 * (vDepGamma η α β X).transpose =
      sdsTheta η α β X.1 X.2 := by
  set u := α • X.1 + β • X.2
  set R := Real.sqrt (1 + minkowskiNormSq η u)
  have hR_eq : Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) = R := rfl
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hu_apply : ∀ ρ, u ρ = α * X.1 ρ + β * X.2 ρ := fun ρ ↦ by
    simp [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum_eta_uCon : ∀ τ, (∑ ρ, η τ ρ * raiseVec η u ρ) = α * X.1 τ + β * X.2 τ := fun τ ↦ by
    have h := lowerVec_raiseVec_apply hη u τ
    rw [lowerVec_apply, hu_apply] at h
    exact h
  have hblock : ∀ M N : Sum ι ι,
      ((vDepGamma η α β X * darbouxTheta0 * (vDepGamma η α β X).transpose :
        Matrix (Sum ι ι) (Sum ι ι) ℝ) M N) =
        ∑ ρ : ι, (vDepGamma η α β X M (Sum.inl ρ) * vDepGamma η α β X N (Sum.inr ρ) -
          vDepGamma η α β X M (Sum.inr ρ) * vDepGamma η α β X N (Sum.inl ρ)) := by
    intro M N
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : ∀ ρ : ι, ((vDepGamma η α β X * darbouxTheta0 :
        Matrix (Sum ι ι) (Sum ι ι) ℝ) M (Sum.inl ρ)) =
        -vDepGamma η α β X M (Sum.inr ρ) := fun ρ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [darbouxTheta0_inl_inl, darbouxTheta0_inr_inl]
    have hR : ∀ ρ : ι, ((vDepGamma η α β X * darbouxTheta0 :
        Matrix (Sum ι ι) (Sum ι ι) ℝ) M (Sum.inr ρ)) =
        vDepGamma η α β X M (Sum.inl ρ) := fun ρ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [darbouxTheta0_inl_inr, darbouxTheta0_inr_inr]
    simp only [hL, hR, Matrix.transpose_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ by ring
  ext M N
  rw [hblock M N]
  cases M with
  | inl μ =>
    cases N with
    | inl ν =>
      simp only [vDepGamma_inl_inl, vDepGamma_inl_inr, hR_eq]
      have hterm : (∑ ρ, ((η μ ρ / R) * (-β * X.1 ν * raiseVec η u ρ * R) -
          (-β * X.1 μ * raiseVec η u ρ * R) * (η ν ρ / R))) =
          -β * X.1 ν * (∑ ρ, η μ ρ * raiseVec η u ρ) +
            β * X.1 μ * (∑ ρ, η ν ρ * raiseVec η u ρ) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ ↦ by field_simp; ring
      rw [hterm, hsum_eta_uCon μ, hsum_eta_uCon ν, sdsTheta_inl_inl]
      ring
    | inr ν =>
      simp only [vDepGamma_inl_inl, vDepGamma_inl_inr, vDepGamma_inr_inl, vDepGamma_inr_inr, hR_eq]
      have hterm : (∑ ρ, ((η μ ρ / R) *
            (((if ν = ρ then 1 else 0) + (2 * α * X.1 ν + β * X.2 ν) * raiseVec η u ρ) * R) -
          (-β * X.1 μ * raiseVec η u ρ * R) * (-(α / β) * η ν ρ / R))) =
          (∑ ρ, if ν = ρ then η μ ρ else 0) +
            (2 * α * X.1 ν + β * X.2 ν) * (∑ ρ, η μ ρ * raiseVec η u ρ) -
            α * X.1 μ * (∑ ρ, η ν ρ * raiseVec η u ρ) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        split_ifs <;> field_simp
        ring
      rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_eta_uCon μ, hsum_eta_uCon ν,
        sdsTheta_inl_inr]
      ring
  | inr μ =>
    cases N with
    | inl ν =>
      simp only [vDepGamma_inl_inl, vDepGamma_inl_inr, vDepGamma_inr_inl, vDepGamma_inr_inr, hR_eq]
      have hterm : (∑ ρ, ((-(α / β) * η μ ρ / R) * (-β * X.1 ν * raiseVec η u ρ * R) -
          (((if μ = ρ then 1 else 0) + (2 * α * X.1 μ + β * X.2 μ) * raiseVec η u ρ) * R) *
            (η ν ρ / R))) =
          α * X.1 ν * (∑ ρ, η μ ρ * raiseVec η u ρ) -
            (∑ ρ, if μ = ρ then η ν ρ else 0) -
            (2 * α * X.1 μ + β * X.2 μ) * (∑ ρ, η ν ρ * raiseVec η u ρ) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        split_ifs <;> field_simp
        all_goals ring
      rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_eta_uCon μ, hsum_eta_uCon ν,
        hη.apply_symm ν μ, sdsTheta_inr_inl]
      ring
    | inr ν =>
      simp only [vDepGamma_inr_inl, vDepGamma_inr_inr, hR_eq]
      have hterm : (∑ ρ, ((-(α / β) * η μ ρ / R) *
            (((if ν = ρ then 1 else 0) + (2 * α * X.1 ν + β * X.2 ν) * raiseVec η u ρ) * R) -
          (((if μ = ρ then 1 else 0) + (2 * α * X.1 μ + β * X.2 μ) * raiseVec η u ρ) * R) *
            (-(α / β) * η ν ρ / R))) =
          -(α / β) * (∑ ρ, if ν = ρ then η μ ρ else 0) +
            (α / β) * (∑ ρ, if μ = ρ then η ν ρ else 0) -
            (α / β) * (2 * α * X.1 ν + β * X.2 ν) * (∑ ρ, η μ ρ * raiseVec η u ρ) +
            (α / β) * (2 * α * X.1 μ + β * X.2 μ) * (∑ ρ, η ν ρ * raiseVec η u ρ) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        split_ifs <;> field_simp
        all_goals ring
      rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_eta_uCon μ, hsum_eta_uCon ν,
        hη.apply_symm ν μ, sdsTheta_inr_inr]
      field_simp
      ring

/-- Forward `2N`-to-`2N` coordinate map `(x_\mu, p_\mu) = (vDepX, vDepP)` of the `v`-dependent
realization on `PhaseSpace ι`. -/
noncomputable def vDepMap (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : PhaseSpace ι :=
  (WithLp.toLp 2 fun μ ↦ vDepX η β μ w, WithLp.toLp 2 fun μ ↦ vDepP η α β μ w)

theorem vDepMap_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    vDepMap η α β w =
      (WithLp.toLp 2 fun μ ↦ vDepX η β μ w, WithLp.toLp 2 fun μ ↦ vDepP η α β μ w) := by
  rw [vDepMap]

@[simp, grind =] theorem vDepMap_fst_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) (μ : ι) :
    (vDepMap η α β w).1 μ = vDepX η β μ w := by
  rw [vDepMap_def]

@[simp, grind =] theorem vDepMap_snd_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) (μ : ι) :
    (vDepMap η α β w).2 μ = vDepP η α β μ w := by
  rw [vDepMap_def]

/-- Inverse `2N`-to-`2N` coordinate map `(x_\mu, p_\mu) \mapsto (\bar y^\mu, \bar \xi_\mu)` of the
`v`-dependent realization. -/
noncomputable def vDepInvMap (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) : PhaseSpace ι :=
  (raiseVec η (vDepInvY η α β X.1 X.2), vDepInvXi η α β X.1 X.2)

theorem vDepInvMap_def (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) :
    vDepInvMap η α β X = (raiseVec η (vDepInvY η α β X.1 X.2), vDepInvXi η α β X.1 X.2) := by
  rw [vDepInvMap]

@[simp, grind =] theorem vDepInvMap_fst (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) :
    (vDepInvMap η α β X).1 = raiseVec η (vDepInvY η α β X.1 X.2) := by
  rw [vDepInvMap_def]

@[simp, grind =] theorem vDepInvMap_snd (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) :
    (vDepInvMap η α β X).2 = vDepInvXi η α β X.1 X.2 := by
  rw [vDepInvMap_def]

/-- Extended coordinate map `z \mapsto X(dc2nProj z)` on `ExtPhaseSpace ι`. -/
noncomputable def extVDepMap (η : Matrix ι ι ℝ) (α β : ℝ) (z : ExtPhaseSpace ι) : PhaseSpace ι :=
  vDepMap η α β (dc2nProj z)

theorem extVDepMap_def (η : Matrix ι ι ℝ) (α β : ℝ) :
    extVDepMap η α β = vDepMap η α β ∘ dc2nProj :=
  funext fun z ↦ by rw [extVDepMap, Function.comp_apply]

@[simp, grind =] theorem extVDepMap_apply (η : Matrix ι ι ℝ) (α β : ℝ) (z : ExtPhaseSpace ι) :
    extVDepMap η α β z = vDepMap η α β (dc2nProj z) := by
  rw [extVDepMap_def, Function.comp_apply]

/-- Unified `2N`-indexed physical coordinate `X_{\mathcal{M}}(z)` on `ExtPhaseSpace ι`. -/
noncomputable def extVDepCoord (η : Matrix ι ι ℝ) (α β : ℝ) (M : Sum ι ι)
    (z : ExtPhaseSpace ι) : ℝ :=
  phaseCoord M (extVDepMap η α β z)

theorem extVDepCoord_def (η : Matrix ι ι ℝ) (α β : ℝ) (M : Sum ι ι) :
    extVDepCoord η α β M = (phaseCoord M ∘ vDepMap η α β) ∘ dc2nProj :=
  funext fun z ↦ by rw [extVDepCoord, extVDepMap_apply]; rfl

@[simp, grind =] theorem extVDepCoord_inl (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι)
    (z : ExtPhaseSpace ι) :
    extVDepCoord η α β (Sum.inl μ) z = vDepX η β μ (dc2nProj z) := by
  rw [extVDepCoord_def]; simp

@[simp, grind =] theorem extVDepCoord_inr (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι)
    (z : ExtPhaseSpace ι) :
    extVDepCoord η α β (Sum.inr μ) z = vDepP η α β μ (dc2nProj z) := by
  rw [extVDepCoord_def]; simp

/-- Iterated flat-then-commutative limit `\alpha = 0`, `\beta \to 0` of `vDepGamma`:
`\Gamma` converges to `[[ \eta, 0 ], [ 0, I ]]` (line 1067). -/
theorem tendsto_vDepGamma_alpha_zero_beta_zero [DecidableEq ι] (η : Matrix ι ι ℝ)
    (X : PhaseSpace ι) (M N : Sum ι ι) :
    Filter.Tendsto (fun β : ℝ ↦ vDepGamma η 0 β X M N) (𝓝 0)
      (𝓝 (match M, N with
        | Sum.inl μ, Sum.inl ν => η μ ν
        | Sum.inl _, Sum.inr _ => 0
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr μ, Sum.inr ν => if μ = ν then 1 else 0)) := by
  have hnorm0 : minkowskiNormSq η (0 : EuclideanSpace ℝ ι) = 0 := by
    simp [minkowskiNormSq_def, minkowskiInner_def]
  have hrad0 : Real.sqrt (1 + minkowskiNormSq η ((0 : ℝ) • X.1 + (0 : ℝ) • X.2)) = 1 := by
    simp [hnorm0]
  have hcont_norm : Continuous (fun β : ℝ ↦
      1 + minkowskiNormSq η ((0 : ℝ) • X.1 + β • X.2)) := by
    simp only [minkowskiNormSq_def, minkowskiInner_def, zero_smul, zero_add, PiLp.smul_apply,
      smul_eq_mul]
    fun_prop
  have hcont_sqrt : Continuous (fun β : ℝ ↦
      Real.sqrt (1 + minkowskiNormSq η ((0 : ℝ) • X.1 + β • X.2))) :=
    Real.continuous_sqrt.comp hcont_norm
  have hcont_raise : ∀ ν, Continuous (fun β : ℝ ↦
      raiseVec η ((0 : ℝ) • X.1 + β • X.2) ν) := fun ν ↦ by
    simp only [raiseVec_apply, zero_smul, zero_add, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  cases M with
  | inl μ =>
    cases N with
    | inl ν =>
      have hc : ContinuousAt (fun β : ℝ ↦ vDepGamma η 0 β X (Sum.inl μ) (Sum.inl ν)) 0 := by
        simp only [vDepGamma_inl_inl]
        exact continuousAt_const.div hcont_sqrt.continuousAt (by rw [hrad0]; exact one_ne_zero)
      simpa [vDepGamma_inl_inl, hnorm0] using hc.tendsto
    | inr ν =>
      have hc : Continuous (fun β : ℝ ↦ vDepGamma η 0 β X (Sum.inl μ) (Sum.inr ν)) := by
        simp only [vDepGamma_inl_inr]
        exact (((continuous_neg.mul continuous_const).mul (hcont_raise ν)).mul hcont_sqrt)
      simpa [vDepGamma_inl_inr, hnorm0] using hc.tendsto 0
  | inr μ =>
    cases N with
    | inl ν =>
      have hzero : (fun β : ℝ ↦ vDepGamma η 0 β X (Sum.inr μ) (Sum.inl ν)) = fun _ ↦ 0 := by
        ext β; simp [vDepGamma_inr_inl]
      rw [hzero]
      exact tendsto_const_nhds
    | inr ν =>
      have hc : Continuous (fun β : ℝ ↦ vDepGamma η 0 β X (Sum.inr μ) (Sum.inr ν)) := by
        simp only [vDepGamma_inr_inr]
        exact (continuous_const.add ((continuous_const.add
          (continuous_id.mul continuous_const)).mul (hcont_raise ν))).mul hcont_sqrt
      simpa [vDepGamma_inr_inr, hnorm0] using hc.tendsto 0

/-- Along the diagonal ray `\alpha = \beta \to 0` (`\beta \ne 0`), the bottom-left block of
`vDepGamma` converges to `-\eta_{\mu\nu}` rather than `0`, witnessing that the joint two-variable
limit `(\alpha, \beta) \to (0, 0)` on line 1067 fails when `\eta_{\mu\nu} \ne 0`. -/
theorem tendsto_vDepGamma_diag_inr_inl [DecidableEq ι] (η : Matrix ι ι ℝ)
    (X : PhaseSpace ι) (μ ν : ι) :
    Filter.Tendsto (fun β : ℝ ↦ vDepGamma η β β X (Sum.inr μ) (Sum.inl ν)) (𝓝[≠] 0)
      (𝓝 (-η μ ν)) := by
  have hnorm0 : minkowskiNormSq η (0 : EuclideanSpace ℝ ι) = 0 := by
    simp [minkowskiNormSq_def, minkowskiInner_def]
  have hrad0 : Real.sqrt (1 + minkowskiNormSq η ((0 : ℝ) • X.1 + (0 : ℝ) • X.2)) = 1 := by
    simp [hnorm0]
  have hcont_norm : Continuous (fun β : ℝ ↦
      1 + minkowskiNormSq η (β • X.1 + β • X.2)) := by
    simp only [minkowskiNormSq_def, minkowskiInner_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    fun_prop
  have hc : ContinuousAt (fun β : ℝ ↦
      -η μ ν / Real.sqrt (1 + minkowskiNormSq η (β • X.1 + β • X.2))) 0 :=
    continuousAt_const.div (Real.continuous_sqrt.comp hcont_norm).continuousAt
      (by rw [hrad0]; exact one_ne_zero)
  have ht : Filter.Tendsto (fun β : ℝ ↦
      -η μ ν / Real.sqrt (1 + minkowskiNormSq η (β • X.1 + β • X.2))) (𝓝[≠] 0)
      (𝓝 (-η μ ν)) := by
    simpa [hnorm0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : β ≠ 0)
  simp [vDepGamma_inr_inl, div_self hβ]

end SymplecticRealizationMatrix

end Papers.arxiv_2509_09568
end
