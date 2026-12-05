/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import PaperLib.Geometry.Riemannian.SchoutenCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Definitions for Gradient Einstein-Type Kähler Manifolds (`arXiv:2503.19596`)

Formalizes the core definitions from Section 1 of Shun Maeta's preprint
*"Classification of gradient Einstein-type Kähler manifolds with $\alpha=0$"* (`arXiv:2503.19596`):

* **Einstein-type manifolds (`\eqref{ETM}`)** via canonical `TauCeti.Manifold.lieDerivMetric`:
  `Papers.arxiv_2503_19596.IsEinsteinType`.
* **Gradient Einstein-type manifolds (`\eqref{getm}`) and $\alpha = 0$ reductions
  (`\eqref{getm0}`, `\eqref{getm00}`)**:
  `Papers.arxiv_2503_19596.IsGradientEinsteinType`,
  `Papers.arxiv_2503_19596.IsGradientEinsteinTypeAlphaZero`,
  `Papers.arxiv_2503_19596.IsNormalizedGradientEinsteinTypeAlphaZero`.
* **Soliton classes and rotational symmetry**:
  `Papers.arxiv_2503_19596.IsGradientYamabeSoliton`,
  `Papers.arxiv_2503_19596.IsGradientAlmostYamabeSoliton`,
  `Papers.arxiv_2503_19596.IsGradientKYamabeSoliton`,
  `Papers.arxiv_2503_19596.IsGradientConformalSoliton`,
  `Papers.arxiv_2503_19596.IsGradientQuasiYamabeSoliton`,
  `Papers.arxiv_2503_19596.IsRotationallySymmetricPotential`.

## Source correspondence

* `main.tex` (`arXiv:2503.19596`, Section 1):
  `\eqref{ETM}`, `\eqref{getm}`, `\eqref{getm0}`, `\eqref{getm00}`, and the five soliton
  specializations.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Manifold Module TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace Papers.arxiv_2503_19596

section Potentials

variable {M : Type*}

/-- A potential function `F : M → ℝ` is **trivial** if it is constant on `M`. -/
def IsTrivialPotential (F : M → ℝ) : Prop :=
  ∀ x y : M, F x = F y

/-- A potential function `F : M → ℝ` is **non-trivial** if it is non-constant on `M`. -/
def IsNontrivialPotential (F : M → ℝ) : Prop :=
  ∃ x y : M, F x ≠ F y

@[simp]
theorem not_isTrivialPotential_iff (F : M → ℝ) :
    ¬ IsTrivialPotential F ↔ IsNontrivialPotential F := by
  simp [IsTrivialPotential, IsNontrivialPotential]

end Potentials

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Einstein-type manifold** (`\eqref{ETM}`):
`α Ric + (β / 2) L_X g + μ X♭ ⊗ X♭ = (ρ R + λ) g` with `(α, β, μ) ≠ (0, 0, 0)`,
`X ∈ 𝔛(M)`, and `λ ∈ C^∞(M)`, using the canonical metric Lie derivative
`TauCeti.Manifold.lieDerivMetric`. -/
def IsEinsteinType (α β μ ρ : ℝ) (X : Π x : M, TangentSpace I x) (lam : M → ℝ) : Prop :=
  (α, β, μ) ≠ (0, 0, 0) ∧
    CMDiff ∞ (T% X) ∧
    ContMDiff I 𝓘(ℝ) ∞ lam ∧
    ∀ (x : M) (u v : TangentSpace I x),
      α * (leviCivitaConnection I M).ricciTensor x u v +
        (β / 2) * lieDerivMetric I X x u v +
        μ * (inner ℝ (X x) u * inner ℝ (X x) v) =
      (ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) * inner ℝ u v

/-- **Gradient Einstein-type manifold** (`\eqref{getm}`):
`α Ric + β ∇∇F + μ ∇F ⊗ ∇F = (ρ R + λ) g` with `(α, β, μ) ≠ (0, 0, 0)` and
`F, λ ∈ C^∞(M)`. -/
def IsGradientEinsteinType (α β μ ρ : ℝ) (F lam : M → ℝ) : Prop :=
  (α, β, μ) ≠ (0, 0, 0) ∧
    ContMDiff I 𝓘(ℝ) ∞ F ∧
    ContMDiff I 𝓘(ℝ) ∞ lam ∧
    ∀ (x : M) (u v : TangentSpace I x),
      α * (leviCivitaConnection I M).ricciTensor x u v +
        β * hessian I F x u v +
        mvfderiv I F x u * mvfderiv I F x v * μ =
      (ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) * inner ℝ u v

/-- Equivalence between `IsEinsteinType` with `X = ∇F` and `IsGradientEinsteinType` for smooth
`F`. -/
theorem isEinsteinType_mgradient_iff {α β μ ρ : ℝ} {F lam : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) ∞ F) :
    IsEinsteinType I α β μ ρ (mgradient I F) lam ↔ IsGradientEinsteinType I α β μ ρ F lam := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I F)) := contMDiff_mgradient hF
  refine ⟨fun ⟨hne, _, hlam, heq⟩ ↦ ⟨hne, hF, hlam, fun x u v ↦ ?_⟩,
    fun ⟨hne, _, hlam, heq⟩ ↦ ⟨hne, hG, hlam, fun x u v ↦ ?_⟩⟩
  · have h := heq x u v
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hF x u v,
      inner_mgradient, inner_mgradient] at h
    linarith
  · have h := heq x u v
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hF x u v,
      inner_mgradient, inner_mgradient]
    linarith

/-- **Gradient Einstein-type equation with `α = 0`** (`\eqref{getm0}`):
`β ∇∇F + μ ∇F ⊗ ∇F = φ g` with `(β, μ) ≠ (0, 0)` and `F, φ ∈ C^∞(M)`. -/
def IsGradientEinsteinTypeAlphaZero (β μ : ℝ) (F phi : M → ℝ) : Prop :=
  (β, μ) ≠ (0, 0) ∧
    ContMDiff I 𝓘(ℝ) ∞ F ∧
    ContMDiff I 𝓘(ℝ) ∞ phi ∧
    ∀ (x : M) (u v : TangentSpace I x),
      β * hessian I F x u v + μ * (mvfderiv I F x u * mvfderiv I F x v) = phi x * inner ℝ u v

/-- **Normalized gradient Einstein-type equation with `α = 0` and `β ≠ 0`** (`\eqref{getm00}`):
`∇∇F = φ g + c ∇F ⊗ ∇F` with `F, φ ∈ C^∞(M)`. -/
def IsNormalizedGradientEinsteinTypeAlphaZero (c : ℝ) (F phi : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ F ∧
    ContMDiff I 𝓘(ℝ) ∞ phi ∧
    ∀ (x : M) (u v : TangentSpace I x),
      hessian I F x u v = phi x * inner ℝ u v + c * (mvfderiv I F x u * mvfderiv I F x v)

/-- Reduction of `\eqref{getm}` with `α = 0` to `\eqref{getm0}` by setting `φ = ρ R + λ`. -/
theorem IsGradientEinsteinType.toAlphaZero {β μ ρ : ℝ} {F lam : M → ℝ}
    (h : IsGradientEinsteinType I 0 β μ ρ F lam) :
    IsGradientEinsteinTypeAlphaZero I β μ F
      (fun x ↦ ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) := by
  rcases h with ⟨hne, hF, hlam, heq⟩
  refine ⟨fun hbm ↦ hne (by rcases hbm with ⟨rfl, rfl⟩; rfl), hF,
    (contMDiff_const.mul (leviCivitaConnection I M).contMDiff_scalarCurvature).add hlam,
    fun x u v ↦ ?_⟩
  have hx := heq x u v
  rw [zero_mul, zero_add] at hx
  linarith

omit [T2Space M] in
/-- Normalization of `\eqref{getm0}` when `β ≠ 0` to `\eqref{getm00}` with `c = -μ / β` and
redefined `φ_norm = φ / β`. -/
theorem IsGradientEinsteinTypeAlphaZero.toNormalized {β μ : ℝ} {F phi : M → ℝ}
    (h : IsGradientEinsteinTypeAlphaZero I β μ F phi) (hβ : β ≠ 0) :
    IsNormalizedGradientEinsteinTypeAlphaZero I (-μ / β) F (fun x ↦ phi x / β) := by
  rcases h with ⟨-, hF, hphi, heq⟩
  refine ⟨hF, hphi.div_const β, fun x u v ↦ ?_⟩
  have hx := congrArg (· / β) (heq x u v)
  field_simp [hβ] at hx ⊢
  linarith

/-! ### Soliton specializations and rotational symmetry -/

/-- **Gradient Yamabe soliton**: `(α, β, μ, ρ) = (0, 1, 0, 1)` with constant `λ`. -/
def IsGradientYamabeSoliton (F : M → ℝ) (lam : ℝ) : Prop :=
  IsGradientEinsteinType I 0 1 0 1 F (fun _ ↦ lam)

/-- **Gradient almost Yamabe soliton**: `(α, β, μ, ρ) = (0, 1, 0, 1)` with smooth `λ`. -/
def IsGradientAlmostYamabeSoliton (F lam : M → ℝ) : Prop :=
  IsGradientEinsteinType I 0 1 0 1 F lam

/-- **Gradient `k`-Yamabe soliton**: `(α, β, μ, ρ) = (0, 1 / (2 (n - 1)), 0, 0)` and
`λ = σ_k(P) - ν` for a constant `ν`, where `σ_k(P)` is `kthSchoutenCurvature I k`. -/
def IsGradientKYamabeSoliton (k : ℕ) (F : M → ℝ) (nu : ℝ) : Prop :=
  IsGradientEinsteinType I 0 (1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))) 0 0 F
    (fun x ↦ kthSchoutenCurvature I k x - nu)

/-- **Gradient conformal soliton**: `(α, β, μ, ρ) = (0, 1, 0, 0)` with smooth `λ`. -/
def IsGradientConformalSoliton (F lam : M → ℝ) : Prop :=
  IsGradientEinsteinType I 0 1 0 0 F lam

/-- **Gradient quasi-Yamabe soliton**: `(α, β, μ, ρ) = (0, 1, -1 / k, 1)` with `k ≠ 0` and
constant `λ`. -/
def IsGradientQuasiYamabeSoliton (k : ℝ) (F : M → ℝ) (lam : ℝ) : Prop :=
  k ≠ 0 ∧ IsGradientEinsteinType I 0 1 (-k⁻¹) 1 F (fun _ ↦ lam)

/-- **Rotational symmetry** in Euclidean space: `(M, g)` is globally smoothly isometric to
`EuclideanSpace ℝ (Fin d)` (`d = finrank ℝ E`) via `Φ`, and `F (Φ x)` depends only on `‖x‖`. -/
def IsRotationallySymmetricPotential (F : M → ℝ) : Prop :=
  ∃ (Φ : RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M) (f : ℝ → ℝ),
    ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), F (Φ x) = f ‖x‖

end Definitions

end Papers.arxiv_2503_19596

end
