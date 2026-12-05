module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.NormalExtremal
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Rank-2 Sub-Riemannian Cylinder Distributions, Forms, and Horizontal Curves

Foundational coordinate, distribution, differential-form, and horizontal-curve definitions for
rank-`2` sub-Riemannian structures on cylinder manifolds `M = Ω × ℝ ⊂ ℝ³`:

1. **Ambient coordinates, cylinder open submanifolds, and directional partial derivatives**:
   `Papers.«arxiv-2505.11284».baseProj`, `Papers.«arxiv-2505.11284».cylinderOpens`,
   `Papers.«arxiv-2505.11284».cylinderProj`, `Papers.«arxiv-2505.11284».partialX1`,
   `Papers.«arxiv-2505.11284».partialX2`, `Papers.«arxiv-2505.11284».partialX3`.
2. **Rank-`2` horizontal frames, annihilating `1`-forms, and Martinet surfaces**:
   `Papers.«arxiv-2505.11284».IsVerticalInvariantOn`,
   `Papers.«arxiv-2505.11284».SatisfiesMixedPartialConditionOn`,
   `Papers.«arxiv-2505.11284».horizFrame`, `Papers.«arxiv-2505.11284».horizEmbedCLM`,
   `Papers.«arxiv-2505.11284».annihilatorOneForm`,
   `Papers.«arxiv-2505.11284».IsAnnihilatingOneForm`,
   `Papers.«arxiv-2505.11284».martinetThreeForm`, `Papers.«arxiv-2505.11284».martinetSurface`.
3. **Horizontal curves, controls, and competing curves**:
   `Papers.«arxiv-2505.11284».IsHorizontalACCurveOn`,
   `Papers.«arxiv-2505.11284».IsHorizontalCurveWithControlOn`,
   `Papers.«arxiv-2505.11284».IsL2HorizontalCurveOn`, `Papers.«arxiv-2505.11284».horizControl`,
   `Papers.«arxiv-2505.11284».IsHorizontalOnInterval`,
   `Papers.«arxiv-2505.11284».IsCompetingCurveFor`,
   `Papers.«arxiv-2505.11284».IsL2CompetingCurveFor`.

## Main declarations

- `Papers.«arxiv-2505.11284».baseProj`, `Papers.«arxiv-2505.11284».cylinderOpens`,
  `Papers.«arxiv-2505.11284».cylinderProj`, `Papers.«arxiv-2505.11284».partialX1`,
  `Papers.«arxiv-2505.11284».partialX2`, `Papers.«arxiv-2505.11284».partialX3`.
- `Papers.«arxiv-2505.11284».IsVerticalInvariantOn`,
  `Papers.«arxiv-2505.11284».SatisfiesMixedPartialConditionOn`,
  `Papers.«arxiv-2505.11284».horizFrame`, `Papers.«arxiv-2505.11284».horizEmbedCLM`,
  `Papers.«arxiv-2505.11284».annihilatorOneForm`, `Papers.«arxiv-2505.11284».IsAnnihilatingOneForm`,
  `Papers.«arxiv-2505.11284».martinetThreeForm`, `Papers.«arxiv-2505.11284».martinetSurface`.
- `Papers.«arxiv-2505.11284».IsHorizontalACCurveOn`,
  `Papers.«arxiv-2505.11284».IsHorizontalCurveWithControlOn`,
  `Papers.«arxiv-2505.11284».IsL2HorizontalCurveOn`, `Papers.«arxiv-2505.11284».horizControl`,
  `Papers.«arxiv-2505.11284».IsHorizontalOnInterval`,
  `Papers.«arxiv-2505.11284».IsCompetingCurveFor`,
  `Papers.«arxiv-2505.11284».IsL2CompetingCurveFor`.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{eq:b-gen-condition}`, `\label{eq:horvf}`, `\label{eq:non-dep-psi}`,
    `\label{eq:our_martinet_surface}`, `main.tex:198–221, 290–308`):
    `Papers.«arxiv-2505.11284».SatisfiesMixedPartialConditionOn`,
    `Papers.«arxiv-2505.11284».horizFrame`, `Papers.«arxiv-2505.11284».IsVerticalInvariantOn`,
    `Papers.«arxiv-2505.11284».IsHorizontalACCurveOn`,
    `Papers.«arxiv-2505.11284».IsHorizontalCurveWithControlOn`,
    `Papers.«arxiv-2505.11284».annihilatorOneForm`, `Papers.«arxiv-2505.11284».martinetSurface`.
  - Section 3 (`main.tex:446`): `Papers.«arxiv-2505.11284».IsCompetingCurveFor`,
    `Papers.«arxiv-2505.11284».IsL2CompetingCurveFor`.
-/

public section

noncomputable section

open Bundle Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Ambient Coordinates, Cylinder Manifold, and Partial Derivatives -/

/-- Planar projection `(x₁, x₂, x₃) ↦ (x₁, x₂)` from `ℝ × ℝ × ℝ` to `ℝ × ℝ`. -/
def baseProj (x : ℝ × ℝ × ℝ) : ℝ × ℝ := (x.1, x.2.1)
theorem baseProj_def : baseProj = fun x : ℝ × ℝ × ℝ ↦ (x.1, x.2.1) := by rfl
@[simp, grind =] theorem baseProj_apply (x : ℝ × ℝ × ℝ) : baseProj x = (x.1, x.2.1) := by rfl

/-- `baseProj` is smooth of every order `C^n` as a continuous linear map. -/
theorem contDiff_baseProj {n : WithTop ℕ∞} : ContDiff ℝ n baseProj :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)

/-- Fréchet derivative of `baseProj` at `x` applied to `v` is `(v.1, v.2.1)`. -/
theorem fderiv_baseProj_apply (x v : ℝ × ℝ × ℝ) : fderiv ℝ baseProj x v = (v.1, v.2.1) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hL : HasFDerivAt baseProj L x := L.hasFDerivAt
  rw [hL.fderiv]; rfl

/-- Open cylinder `M = Ω × ℝ ⊂ ℝ × ℝ × ℝ` over a planar open set `Ω : Opens (ℝ × ℝ)`. -/
def cylinderOpens (Ω : Opens (ℝ × ℝ)) : Opens (ℝ × ℝ × ℝ) :=
  ⟨{x : ℝ × ℝ × ℝ | (x.1, x.2.1) ∈ Ω}, Ω.isOpen.preimage (contDiff_baseProj (n := ∞)).continuous⟩
theorem cylinderOpens_def (Ω : Opens (ℝ × ℝ)) :
    (cylinderOpens Ω : Set (ℝ × ℝ × ℝ)) = {x : ℝ × ℝ × ℝ | (x.1, x.2.1) ∈ Ω} := by rfl
@[simp, grind =] theorem mem_cylinderOpens_iff {Ω : Opens (ℝ × ℝ)} {x : ℝ × ℝ × ℝ} :
    x ∈ cylinderOpens Ω ↔ (x.1, x.2.1) ∈ Ω := by rfl

/-- Smooth manifold projection `π : cylinderOpens Ω → Ω` sending `x` to `(x₁, x₂)`. -/
def cylinderProj (Ω : Opens (ℝ × ℝ)) (x : cylinderOpens Ω) : Ω :=
  ⟨baseProj x.1, by simpa only [baseProj_apply] using mem_cylinderOpens_iff.mp x.2⟩
theorem cylinderProj_def (Ω : Opens (ℝ × ℝ)) (x : cylinderOpens Ω) :
    cylinderProj Ω x =
      ⟨baseProj x.1, by simpa only [baseProj_apply] using mem_cylinderOpens_iff.mp x.2⟩ := by rfl
@[simp, grind =] theorem coe_cylinderProj (Ω : Opens (ℝ × ℝ)) (x : cylinderOpens Ω) :
    (cylinderProj Ω x : ℝ × ℝ) = baseProj x.1 := by rfl

/-- `cylinderProj Ω` is smooth (`C^∞`) between the open submanifolds `cylinderOpens Ω` and `Ω`. -/
theorem contMDiff_cylinderProj (Ω : Opens (ℝ × ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (cylinderProj Ω) :=
  (ContMDiff.subtypeVal_comp_iff Ω (cylinderProj Ω)).mp
    ((contDiff_baseProj (n := ∞)).contMDiff.comp contMDiff_subtype_val)

/-- Directional partial derivative `∂f/∂x₁` along the first coordinate of `ℝ × ℝ × ℝ`. -/
def partialX1 (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) : ℝ := deriv (fun s ↦ f (s, x.2.1, x.2.2)) x.1
theorem partialX1_def :
    partialX1 = fun f x ↦ deriv (fun s ↦ f (s, x.2.1, x.2.2)) x.1 := by rfl
@[simp, grind =] theorem partialX1_apply (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) :
    partialX1 f x = deriv (fun s ↦ f (s, x.2.1, x.2.2)) x.1 := by rfl

/-- Directional partial derivative `∂f/∂x₂` along the second coordinate of `ℝ × ℝ × ℝ`. -/
def partialX2 (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) : ℝ := deriv (fun s ↦ f (x.1, s, x.2.2)) x.2.1
theorem partialX2_def :
    partialX2 = fun f x ↦ deriv (fun s ↦ f (x.1, s, x.2.2)) x.2.1 := by rfl
@[simp, grind =] theorem partialX2_apply (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) :
    partialX2 f x = deriv (fun s ↦ f (x.1, s, x.2.2)) x.2.1 := by rfl

/-- Directional partial derivative `∂f/∂x₃` along the third coordinate of `ℝ × ℝ × ℝ`. -/
def partialX3 (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) : ℝ := deriv (fun s ↦ f (x.1, x.2.1, s)) x.2.2
theorem partialX3_def :
    partialX3 = fun f x ↦ deriv (fun s ↦ f (x.1, x.2.1, s)) x.2.2 := by rfl
@[simp, grind =] theorem partialX3_apply (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) :
    partialX3 f x = deriv (fun s ↦ f (x.1, x.2.1, s)) x.2.2 := by rfl

/-- When `f` is differentiable at `x`, `partialX1 f x` equals `fderiv ℝ f x (1, 0, 0)`. -/
theorem partialX1_eq_fderiv {f : (ℝ × ℝ × ℝ) → ℝ} {x : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    partialX1 f x = fderiv ℝ f x (1, 0, 0) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, x.2.1, x.2.2)) (1, 0, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
  exact (hf.hasFDerivAt.comp_hasDerivAt x.1 hline).deriv

/-- When `f` is differentiable at `x`, `partialX2 f x` equals `fderiv ℝ f x (0, 1, 0)`. -/
theorem partialX2_eq_fderiv {f : (ℝ × ℝ × ℝ) → ℝ} {x : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    partialX2 f x = fderiv ℝ f x (0, 1, 0) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (x.1, s, x.2.2)) (0, 1, 0) x.2.1 :=
    (hasDerivAt_const x.2.1 x.1).prodMk
      ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
  exact (hf.hasFDerivAt.comp_hasDerivAt x.2.1 hline).deriv

/-- When `f` is differentiable at `x`, `partialX3 f x` equals `fderiv ℝ f x (0, 0, 1)`. -/
theorem partialX3_eq_fderiv {f : (ℝ × ℝ × ℝ) → ℝ} {x : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    partialX3 f x = fderiv ℝ f x (0, 0, 1) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (x.1, x.2.1, s)) (0, 0, 1) x.2.2 :=
    (hasDerivAt_const x.2.2 x.1).prodMk
      ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
  exact (hf.hasFDerivAt.comp_hasDerivAt x.2.2 hline).deriv

/-- Coordinate expansion of `fderiv ℝ f x v` in terms of `partialX1`, `partialX2`, `partialX3`. -/
theorem fderiv_apply_eq_partials {f : (ℝ × ℝ × ℝ) → ℝ} {x : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ f x v = v.1 * partialX1 f x + v.2.1 * partialX2 f x + v.2.2 * partialX3 f x := by
  have hv : v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) + v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    rcases v with ⟨a, b, c⟩; ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    partialX1_eq_fderiv hf, partialX2_eq_fderiv hf, partialX3_eq_fderiv hf]

/-! ### Section 2: Horizontal Distribution `𝒟`, Annihilating `1`-Forms, and Martinet Surface -/

section HorizontalStructure
variable (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)

/-- A function `ψ : ℝ³ → ℝ` is vertically invariant on `cylinderOpens Ω` if `∂ψ/∂x₃ = 0` on
`cylinderOpens Ω`. -/
def IsVerticalInvariantOn : Prop := ∀ x ∈ cylinderOpens Ω, partialX3 ψ x = 0
theorem isVerticalInvariantOn_def :
    IsVerticalInvariantOn Ω ψ = ∀ x ∈ cylinderOpens Ω, partialX3 ψ x = 0 := by rfl
@[simp, grind =] theorem isVerticalInvariantOn_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ} :
    IsVerticalInvariantOn Ω ψ ↔ ∀ x ∈ cylinderOpens Ω, partialX3 ψ x = 0 := by rfl

/-- Any differentiable function on `cylinderOpens Ω` with `∂ψ/∂x₃ = 0` is constant along every
vertical line `{ (x₁, x₂) } × ℝ` inside `cylinderOpens Ω`. -/
theorem IsVerticalInvariantOn.apply_vertical_eq {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ ψ (cylinderOpens Ω)) (hinv : IsVerticalInvariantOn Ω ψ)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ cylinderOpens Ω) (z : ℝ) :
    ψ (x.1, x.2.1, z) = ψ x := by
  let φ : ℝ → ℝ := fun s ↦ ψ (x.1, x.2.1, s)
  have hmem : ∀ s : ℝ, (x.1, x.2.1, s) ∈ cylinderOpens Ω := fun _ ↦ hx
  have hφ_diff : Differentiable ℝ φ := fun s ↦
    ((hdiff _ (hmem s)).differentiableAt ((cylinderOpens Ω).isOpen.mem_nhds (hmem s))).comp s
      ((differentiableAt_const x.1).prodMk
        ((differentiableAt_const x.2.1).prodMk differentiableAt_id))
  exact is_const_of_deriv_eq_zero hφ_diff (fun s ↦ hinv (x.1, x.2.1, s) (hmem s)) z x.2.2

/-- Mixed partial non-vanishing bracket-generating condition on `cylinderOpens Ω`: at every point
`x ∈ cylinderOpens Ω`, some iterated partial `(∂_{x₂})^m (∂_{x₁})^n ψ (x)` is nonzero. -/
def SatisfiesMixedPartialConditionOn : Prop :=
  ∀ x ∈ cylinderOpens Ω, ∃ n m : ℕ, (partialX2^[m] (partialX1^[n] ψ)) x ≠ 0
theorem satisfiesMixedPartialConditionOn_def :
    SatisfiesMixedPartialConditionOn Ω ψ =
      ∀ x ∈ cylinderOpens Ω, ∃ n m : ℕ, (partialX2^[m] (partialX1^[n] ψ)) x ≠ 0 := by rfl
@[simp, grind =] theorem satisfiesMixedPartialConditionOn_iff
    {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ} :
    SatisfiesMixedPartialConditionOn Ω ψ ↔
      ∀ x ∈ cylinderOpens Ω, ∃ n m : ℕ, (partialX2^[m] (partialX1^[n] ψ)) x ≠ 0 := by rfl

end HorizontalStructure

section FrameAndForms
/-- Canonical rank-`2` horizontal frame `X₁(x) = (1, 0, 0)` and `X₂(x) = (0, 1, ψ(x))` on `ℝ³`. -/
def horizFrame (ψ : (ℝ × ℝ × ℝ) → ℝ) : Fin 2 → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)
  | 0 => fun _ ↦ (1, 0, 0)
  | 1 => fun x ↦ (0, 1, ψ x)
theorem horizFrame_def (ψ : (ℝ × ℝ × ℝ) → ℝ) (i : Fin 2) (x : ℝ × ℝ × ℝ) :
    horizFrame ψ i x = if i = 0 then (1, 0, 0) else (0, 1, ψ x) := by fin_cases i <;> rfl
@[simp, grind =] theorem horizFrame_zero (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) :
    horizFrame ψ 0 x = (1, 0, 0) := by rfl
@[simp, grind =] theorem horizFrame_one (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) :
    horizFrame ψ 1 x = (0, 1, ψ x) := by rfl

/-- Continuous linear embedding `(u₁, u₂) ↦ u₁ X₁(x) + u₂ X₂(x) = (u₁, u₂, ψ(x) u₂)` of planar
controls into `ℝ × ℝ × ℝ` at base point `x`. -/
def horizEmbedCLM (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ψ x • ContinuousLinearMap.snd ℝ ℝ ℝ))
theorem horizEmbedCLM_def (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) :
    horizEmbedCLM ψ x =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ψ x • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by rfl
@[simp, grind =] theorem horizEmbedCLM_apply (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) (u : ℝ × ℝ) :
    horizEmbedCLM ψ x u = (u.1, u.2, ψ x * u.2) := by rfl

/-- `horizEmbedCLM ψ x u` expands as `u.1 • horizFrame ψ 0 x + u.2 • horizFrame ψ 1 x`. -/
theorem horizEmbedCLM_eq_smul_horizFrame (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) (u : ℝ × ℝ) :
    horizEmbedCLM ψ x u = u.1 • horizFrame ψ 0 x + u.2 • horizFrame ψ 1 x := by
  ext <;> simp [mul_comm]

/-- Every `horizEmbedCLM ψ x u` belongs to `TauCeti.frameDistribution (horizFrame ψ) x`. -/
theorem horizEmbedCLM_mem_frameDistribution (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) (u : ℝ × ℝ) :
    horizEmbedCLM ψ x u ∈ TauCeti.frameDistribution (horizFrame ψ) x := by
  rw [horizEmbedCLM_eq_smul_horizFrame]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (TauCeti.apply_mem_frameDistribution (horizFrame ψ) x 0))
    (Submodule.smul_mem _ _ (TauCeti.apply_mem_frameDistribution (horizFrame ψ) x 1))

/-- Membership characterization of `TauCeti.frameDistribution (horizFrame ψ) x`:
`v ∈ 𝒟_x` if and only if `v₃ = v₂ * ψ(x)`. -/
theorem mem_frameDistribution_horizFrame_iff (ψ : (ℝ × ℝ × ℝ) → ℝ) (x v : ℝ × ℝ × ℝ) :
    v ∈ TauCeti.frameDistribution (horizFrame ψ) x ↔ v.2.2 = v.2.1 * ψ x := by
  constructor
  · intro hv
    have hle : TauCeti.frameDistribution (horizFrame ψ) x ≤
        LinearMap.ker
          ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            ψ x • ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))) := by
      rw [TauCeti.frameDistribution_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [LinearMap.mem_ker]
    exact eq_of_sub_eq_zero (by simpa [mul_comm] using hle hv)
  · intro hv
    have heq : v = horizEmbedCLM ψ x (v.1, v.2.1) := by
      rcases v with ⟨a, b, c⟩; dsimp at hv; ext <;> simp [hv, mul_comm]
    rw [heq]; exact horizEmbedCLM_mem_frameDistribution ψ x (v.1, v.2.1)

/-- Explicit horizontal frame decomposition: `v ∈ 𝒟_x` iff `v = v₁ X₁(x) + v₂ X₂(x)`. -/
theorem mem_frameDistribution_horizFrame_iff_eq_smul (ψ : (ℝ × ℝ × ℝ) → ℝ) (x v : ℝ × ℝ × ℝ) :
    v ∈ TauCeti.frameDistribution (horizFrame ψ) x ↔
      v = v.1 • horizFrame ψ 0 x + v.2.1 • horizFrame ψ 1 x := by
  rw [mem_frameDistribution_horizFrame_iff]
  rcases v with ⟨a, b, c⟩
  exact ⟨fun hc ↦ by dsimp at hc; ext <;> simp [hc],
    fun hv ↦ by simpa using congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) hv⟩

/-- Coordinate decomposition of a vector `v ∈ TauCeti.frameDistribution (horizFrame ψ) x`. -/
theorem eq_smul_horizFrame_of_mem_frameDistribution {ψ : (ℝ × ℝ × ℝ) → ℝ} {x v : ℝ × ℝ × ℝ}
    (hv : v ∈ TauCeti.frameDistribution (horizFrame ψ) x) :
    v = v.1 • horizFrame ψ 0 x + v.2.1 • horizFrame ψ 1 x :=
  (mem_frameDistribution_horizFrame_iff_eq_smul ψ x v).mp hv

/-- The horizontal distribution `TauCeti.frameDistribution (horizFrame ψ) x` has constant rank `2`
at every point `x : ℝ × ℝ × ℝ`. -/
theorem finrank_frameDistribution_horizFrame (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) :
    Module.finrank ℝ (TauCeti.frameDistribution (horizFrame ψ) x) = 2 := by
  have hli : LinearIndependent ℝ (horizFrame ψ · x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; fin_cases i
    · simpa [Fin.sum_univ_two] using congrArg Prod.fst hc
    · simpa [Fin.sum_univ_two] using congrArg (fun q ↦ q.2.1) hc
  rw [TauCeti.frameDistribution_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- Smooth coordinate `1`-form `dx₁` on `cylinderOpens Ω`. -/
def coordOneFormX1 (Ω : Opens (ℝ × ℝ)) :
    TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) contMDiff_subtype_val
    (TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))
theorem coordOneFormX1_def (Ω : Opens (ℝ × ℝ)) :
    coordOneFormX1 Ω =
      TauCeti.SmoothForm.mpullback (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) contMDiff_subtype_val
        (TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ
          (0 : Fin 1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) := by rfl
@[simp, grind =] theorem coordOneFormX1_apply (Ω : Opens (ℝ × ℝ)) (x : cylinderOpens Ω)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    (coordOneFormX1 Ω).1 x ![v] = (NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)).1 := by
  rw [coordOneFormX1_def, TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.const_apply]; simp

/-- Smooth coordinate `1`-form `dx₂` on `cylinderOpens Ω`. -/
def coordOneFormX2 (Ω : Opens (ℝ × ℝ)) :
    TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) contMDiff_subtype_val
    (TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
theorem coordOneFormX2_def (Ω : Opens (ℝ × ℝ)) :
    coordOneFormX2 Ω =
      TauCeti.SmoothForm.mpullback (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) contMDiff_subtype_val
        (TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ
          (0 : Fin 1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) := by rfl
@[simp, grind =] theorem coordOneFormX2_apply (Ω : Opens (ℝ × ℝ)) (x : cylinderOpens Ω)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    (coordOneFormX2 Ω).1 x ![v] = (NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)).2.1 := by
  rw [coordOneFormX2_def, TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.const_apply]; simp

/-- Smooth coordinate `1`-form `dx₃` on `cylinderOpens Ω`. -/
def coordOneFormX3 (Ω : Opens (ℝ × ℝ)) :
    TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) contMDiff_subtype_val
    (TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
theorem coordOneFormX3_def (Ω : Opens (ℝ × ℝ)) :
    coordOneFormX3 Ω =
      TauCeti.SmoothForm.mpullback (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) contMDiff_subtype_val
        (TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ
          (0 : Fin 1) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) := by rfl
@[simp, grind =] theorem coordOneFormX3_apply (Ω : Opens (ℝ × ℝ)) (x : cylinderOpens Ω)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    (coordOneFormX3 Ω).1 x ![v] = (NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)).2.2 := by
  rw [coordOneFormX3_def, TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.const_apply]; simp

/-- The coordinate `1`-forms `dx₁`, `dx₂`, `dx₃` on `cylinderOpens Ω` are closed. -/
theorem isClosed_coordOneFormX1 (Ω : Opens (ℝ × ℝ)) : (coordOneFormX1 Ω).IsClosed :=
  (TauCeti.SmoothForm.isClosed_const _).mpullback _ _
theorem isClosed_coordOneFormX2 (Ω : Opens (ℝ × ℝ)) : (coordOneFormX2 Ω).IsClosed :=
  (TauCeti.SmoothForm.isClosed_const _).mpullback _ _
theorem isClosed_coordOneFormX3 (Ω : Opens (ℝ × ℝ)) : (coordOneFormX3 Ω).IsClosed :=
  (TauCeti.SmoothForm.isClosed_const _).mpullback _ _

/-- Smooth canonical annihilating `1`-form `ζ := dx₃ - ψ dx₂` on `cylinderOpens Ω`. -/
def annihilatorOneForm (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) :
    TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1 :=
  coordOneFormX3 Ω - TauCeti.SmoothForm.funSMulₗ ⟨fun x ↦ ψ x.1, fun x ↦
    ContMDiffAt.comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ)) x
      (f := fun y : cylinderOpens Ω ↦ (y : ℝ × ℝ × ℝ)) (g := ψ)
      ((hψ x.1 x.2).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds x.2)).contMDiffAt
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := cylinderOpens Ω) x)⟩
    (coordOneFormX2 Ω)
theorem annihilatorOneForm_def (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) :
    annihilatorOneForm Ω ψ hψ =
      coordOneFormX3 Ω - TauCeti.SmoothForm.funSMulₗ ⟨fun x ↦ ψ x.1, fun x ↦
        ContMDiffAt.comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ)) x
          (f := fun y : cylinderOpens Ω ↦ (y : ℝ × ℝ × ℝ)) (g := ψ)
          ((hψ x.1 x.2).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds x.2)).contMDiffAt
          (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := cylinderOpens Ω) x)⟩
        (coordOneFormX2 Ω) := by rfl

@[simp, grind =] theorem annihilatorOneForm_apply (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (x : cylinderOpens Ω)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    (annihilatorOneForm Ω ψ hψ).1 x ![v] =
      (NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)).2.2 -
      ψ x.1 * (NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)).2.1 := by
  let g : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), cylinderOpens Ω; ℝ⟯ :=
    ⟨fun x ↦ ψ x.1, fun x ↦
      ContMDiffAt.comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ)) x
        (f := fun y : cylinderOpens Ω ↦ (y : ℝ × ℝ × ℝ)) (g := ψ)
        ((hψ x.1 x.2).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds x.2)).contMDiffAt
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := cylinderOpens Ω) x)⟩
  have hsub : (annihilatorOneForm Ω ψ hψ).1 =
      (coordOneFormX3 Ω).1 + (-(TauCeti.SmoothForm.funSMulₗ g (coordOneFormX2 Ω))).1 := by
    rw [annihilatorOneForm_def, sub_eq_add_neg, TauCeti.SmoothForm.add_toRoughForm]
  rw [hsub, Pi.add_apply, TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply,
    TauCeti.SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, coordOneFormX3_apply, coordOneFormX2_apply,
    sub_eq_add_neg]; rfl

/-- Kernel characterization for `annihilatorOneForm Ω ψ hψ` at `x : cylinderOpens Ω`. -/
theorem mem_kerDistribution_annihilatorOneForm_iff (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (x : cylinderOpens Ω)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    v ∈ (annihilatorOneForm Ω ψ hψ).kerDistribution x ↔
      (NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)).2.2 =
      (NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)).2.1 * ψ x.1 := by
  rw [TauCeti.SmoothForm.mem_kerDistribution, annihilatorOneForm_apply, sub_eq_zero, mul_comm]

/-- A smooth `1`-form `ζ` on `cylinderOpens Ω` is an annihilating `1`-form for `horizFrame ψ` if
`ker(ζ_x) = 𝒟_x` at every `x : cylinderOpens Ω`. -/
def IsAnnihilatingOneForm (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1) : Prop :=
  ∀ (x : cylinderOpens Ω) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x),
    v ∈ ζ.kerDistribution x ↔ NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v) ∈
      TauCeti.frameDistribution (horizFrame ψ) x.1
theorem isAnnihilatingOneForm_def (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1) :
    IsAnnihilatingOneForm Ω ψ ζ =
      ∀ (x : cylinderOpens Ω) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x),
        v ∈ ζ.kerDistribution x ↔ NormedSpace.fromTangentSpace x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v) ∈
          TauCeti.frameDistribution (horizFrame ψ) x.1 := by rfl
@[simp, grind =] theorem isAnnihilatingOneForm_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1} :
    IsAnnihilatingOneForm Ω ψ ζ ↔
      ∀ (x : cylinderOpens Ω) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x),
        v ∈ ζ.kerDistribution x ↔ NormedSpace.fromTangentSpace x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v) ∈
          TauCeti.frameDistribution (horizFrame ψ) x.1 := by rfl

/-- `annihilatorOneForm Ω ψ hψ` is an annihilating `1`-form for `horizFrame ψ` on
`cylinderOpens Ω`. -/
theorem isAnnihilatingOneForm_annihilatorOneForm (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) :
    IsAnnihilatingOneForm Ω ψ (annihilatorOneForm Ω ψ hψ) := by
  rw [isAnnihilatingOneForm_iff]; intro x v
  rw [mem_kerDistribution_annihilatorOneForm_iff, mem_frameDistribution_horizFrame_iff]

/-- Martinet `3`-form `ζ ∧ dζ` associated to a smooth `1`-form `ζ` on `cylinderOpens Ω`. -/
def martinetThreeForm {Ω : Opens (ℝ × ℝ)}
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1) :
    TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ (1 + 2) :=
  TauCeti.SmoothForm.wedge ζ (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 ζ)
theorem martinetThreeForm_def {Ω : Opens (ℝ × ℝ)}
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1) :
    martinetThreeForm ζ =
      TauCeti.SmoothForm.wedge ζ (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 ζ) := by rfl
@[simp, grind =] theorem coe_martinetThreeForm {Ω : Opens (ℝ × ℝ)}
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1) :
    (martinetThreeForm ζ : TauCeti.RoughForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ (1 + 2)) =
      TauCeti.RoughForm.wedge ζ.1 (TauCeti.mextDeriv ζ.1) := by
  rw [martinetThreeForm_def, TauCeti.SmoothForm.coe_wedge, TauCeti.mextDerivₗ_apply]

/-- Martinet surface `Σ = { x ∈ M | (ζ ∧ dζ)_x = 0 }` of `ζ` in `cylinderOpens Ω`. -/
def martinetSurface {Ω : Opens (ℝ × ℝ)}
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1) : Set (cylinderOpens Ω) :=
  {x | (martinetThreeForm ζ).1 x = 0}
theorem martinetSurface_def {Ω : Opens (ℝ × ℝ)}
    (ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1) :
    martinetSurface ζ = {x | (martinetThreeForm ζ).1 x = 0} := by rfl
@[simp, grind =] theorem mem_martinetSurface_iff {Ω : Opens (ℝ × ℝ)}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1} {x : cylinderOpens Ω} :
    x ∈ martinetSurface ζ ↔ (martinetThreeForm ζ).1 x = 0 := by rfl

end FrameAndForms

/-! ### Section 3: Horizontal Curves, Controls, and Competing Curves -/

section CurvesAndControls
variable (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)

/-- An absolutely continuous curve `η : [t₁, t₂] → M` is horizontal on `[t₁, t₂]` if `t₁ ≤ t₂`,
`η([t₁, t₂]) ⊆ cylinderOpens Ω`, `η` is absolutely continuous on `[t₁, t₂]`, and `η'(t) ∈ 𝒟_{η(t)}`
for almost every `t ∈ [t₁, t₂]`. -/
def IsHorizontalACCurveOn (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) : Prop :=
  t₁ ≤ t₂ ∧ (∀ t ∈ Icc t₁ t₂, η t ∈ cylinderOpens Ω) ∧
    AbsolutelyContinuousOnInterval η t₁ t₂ ∧
    ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), deriv η t ∈ TauCeti.frameDistribution (horizFrame ψ) (η t)
theorem isHorizontalACCurveOn_def (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) :
    IsHorizontalACCurveOn Ω ψ η t₁ t₂ =
      (t₁ ≤ t₂ ∧ (∀ t ∈ Icc t₁ t₂, η t ∈ cylinderOpens Ω) ∧
        AbsolutelyContinuousOnInterval η t₁ t₂ ∧
        ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
          deriv η t ∈ TauCeti.frameDistribution (horizFrame ψ) (η t)) := by rfl
@[simp, grind =] theorem isHorizontalACCurveOn_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} :
    IsHorizontalACCurveOn Ω ψ η t₁ t₂ ↔
      t₁ ≤ t₂ ∧ (∀ t ∈ Icc t₁ t₂, η t ∈ cylinderOpens Ω) ∧
        AbsolutelyContinuousOnInterval η t₁ t₂ ∧
        ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
          deriv η t ∈ TauCeti.frameDistribution (horizFrame ψ) (η t) := by rfl

/-- An absolutely continuous curve `η` on `[t₁, t₂]` has `L²` horizontal control `u : ℝ → ℝ × ℝ`
if `u ∈ L²([t₁, t₂], ℝ²)` and `η'(t) = u₁(t) X₁(η(t)) + u₂(t) X₂(η(t))` a.e. on `[t₁, t₂]`. -/
def IsHorizontalCurveWithControlOn (η : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) : Prop :=
  t₁ ≤ t₂ ∧ (∀ t ∈ Icc t₁ t₂, η t ∈ cylinderOpens Ω) ∧
    AbsolutelyContinuousOnInterval η t₁ t₂ ∧ MemLp u 2 (volume.restrict (Icc t₁ t₂)) ∧
    ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      deriv η t = (u t).1 • horizFrame ψ 0 (η t) + (u t).2 • horizFrame ψ 1 (η t)
theorem isHorizontalCurveWithControlOn_def (η : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) :
    IsHorizontalCurveWithControlOn Ω ψ η u t₁ t₂ =
      (t₁ ≤ t₂ ∧ (∀ t ∈ Icc t₁ t₂, η t ∈ cylinderOpens Ω) ∧
        AbsolutelyContinuousOnInterval η t₁ t₂ ∧ MemLp u 2 (volume.restrict (Icc t₁ t₂)) ∧
        ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
          deriv η t = (u t).1 • horizFrame ψ 0 (η t) + (u t).2 • horizFrame ψ 1 (η t)) := by rfl
@[simp, grind =] theorem isHorizontalCurveWithControlOn_iff {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {η : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ} :
    IsHorizontalCurveWithControlOn Ω ψ η u t₁ t₂ ↔
      t₁ ≤ t₂ ∧ (∀ t ∈ Icc t₁ t₂, η t ∈ cylinderOpens Ω) ∧
        AbsolutelyContinuousOnInterval η t₁ t₂ ∧ MemLp u 2 (volume.restrict (Icc t₁ t₂)) ∧
        ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
          deriv η t = (u t).1 • horizFrame ψ 0 (η t) + (u t).2 • horizFrame ψ 1 (η t) := by rfl

/-- Existence of an `L²` horizontal control for `η` on `[t₁, t₂]`. -/
def IsL2HorizontalCurveOn (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) : Prop :=
  ∃ u, IsHorizontalCurveWithControlOn Ω ψ η u t₁ t₂
theorem isL2HorizontalCurveOn_def (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) :
    IsL2HorizontalCurveOn Ω ψ η t₁ t₂ = ∃ u, IsHorizontalCurveWithControlOn Ω ψ η u t₁ t₂ := by rfl
@[simp, grind =] theorem isL2HorizontalCurveOn_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} :
    IsL2HorizontalCurveOn Ω ψ η t₁ t₂ ↔ ∃ u, IsHorizontalCurveWithControlOn Ω ψ η u t₁ t₂ := by rfl

/-- Canonical horizontal control `((η' t).1, (η' t).2.1)` extracted from the planar velocity
components of `η`. -/
def horizControl (η : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ := ((deriv η t).1, (deriv η t).2.1)
theorem horizControl_def (η : ℝ → ℝ × ℝ × ℝ) :
    horizControl η = fun t ↦ ((deriv η t).1, (deriv η t).2.1) := by rfl
@[simp, grind =] theorem horizControl_apply (η : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    horizControl η t = ((deriv η t).1, (deriv η t).2.1) := by rfl

omit Ω ψ in
/-- Along any horizontal AC curve on `[t₁, t₂]`, `horizControl η` reconstructs `deriv η` a.e. -/
theorem IsHorizontalACCurveOn.ae_deriv_eq_horizControl {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (h : IsHorizontalACCurveOn Ω ψ η t₁ t₂) :
    ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      deriv η t = (horizControl η t).1 • horizFrame ψ 0 (η t) +
        (horizControl η t).2 • horizFrame ψ 1 (η t) :=
  h.2.2.2.mono fun _ ht ↦ eq_smul_horizFrame_of_mem_frameDistribution ht

omit Ω ψ in
/-- Any `L²` control of `η` on `[t₁, t₂]` agrees almost everywhere with `horizControl η`. -/
theorem IsHorizontalCurveWithControlOn.ae_eq_horizControl {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {η : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ}
    (h : IsHorizontalCurveWithControlOn Ω ψ η u t₁ t₂) :
    u =ᵐ[volume.restrict (Icc t₁ t₂)] horizControl η :=
  h.2.2.2.2.mono fun t ht ↦ by
    have h1 : (deriv η t).1 = (u t).1 := by simpa using congrArg Prod.fst ht
    have h2 : (deriv η t).2.1 = (u t).2 := by simpa using congrArg (fun q ↦ q.2.1) ht
    ext <;> simp [h1, h2]

omit Ω ψ in
/-- Every curve with an `L²` horizontal control on `[t₁, t₂]` is a horizontal AC curve. -/
theorem IsHorizontalCurveWithControlOn.isHorizontalACCurveOn {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {η : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ}
    (h : IsHorizontalCurveWithControlOn Ω ψ η u t₁ t₂) :
    IsHorizontalACCurveOn Ω ψ η t₁ t₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.mono fun t ht ↦ by
    rw [ht]; exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (TauCeti.apply_mem_frameDistribution (horizFrame ψ) (η t) 0))
      (Submodule.smul_mem _ _ (TauCeti.apply_mem_frameDistribution (horizFrame ψ) (η t) 1))⟩

omit Ω ψ in
/-- Every `L²`-horizontal curve on `[t₁, t₂]` is a horizontal AC curve. -/
theorem IsL2HorizontalCurveOn.isHorizontalACCurveOn {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (h : IsL2HorizontalCurveOn Ω ψ η t₁ t₂) :
    IsHorizontalACCurveOn Ω ψ η t₁ t₂ := by
  rcases h with ⟨u, hu⟩; exact hu.isHorizontalACCurveOn

omit Ω ψ in
/-- A horizontal AC curve whose canonical control lies in `L²([t₁, t₂])` satisfies
`IsHorizontalCurveWithControlOn` with control `horizControl η`. -/
theorem IsHorizontalACCurveOn.isHorizontalCurveWithControlOn_horizControl {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}
    (h : IsHorizontalACCurveOn Ω ψ η t₁ t₂)
    (hlp : MemLp (horizControl η) 2 (volume.restrict (Icc t₁ t₂))) :
    IsHorizontalCurveWithControlOn Ω ψ η (horizControl η) t₁ t₂ :=
  ⟨h.1, h.2.1, h.2.2.1, hlp, h.ae_deriv_eq_horizControl⟩

omit Ω ψ in
/-- Monotonicity of `IsHorizontalACCurveOn` with respect to subintervals `[s₁, s₂] ⊆ [t₁, t₂]`. -/
theorem IsHorizontalACCurveOn.mono {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ} (h : IsHorizontalACCurveOn Ω ψ η t₁ t₂)
    (ht₁ : t₁ ≤ s₁) (hs : s₁ ≤ s₂) (ht₂ : s₂ ≤ t₂) :
    IsHorizontalACCurveOn Ω ψ η s₁ s₂ := by
  have hsub : Icc s₁ s₂ ⊆ Icc t₁ t₂ := Icc_subset_Icc ht₁ ht₂
  have hu : uIcc s₁ s₂ ⊆ uIcc t₁ t₂ := by rwa [uIcc_of_le hs, uIcc_of_le h.1]
  exact ⟨hs, fun t ht ↦ h.2.1 t (hsub ht), h.2.2.1.mono hu,
    ae_restrict_of_ae_restrict_of_subset hsub h.2.2.2⟩

/-- Interval-general horizontality of `η : ℝ → ℝ³` on a nonempty order-connected interval `I ⊆ ℝ`:
`η` maps `I` into `cylinderOpens Ω` and restricts to a horizontal AC curve on every compact
subinterval `[t₁, t₂] ⊆ I`. -/
def IsHorizontalOnInterval (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ OrdConnected I ∧ (∀ t ∈ I, η t ∈ cylinderOpens Ω) ∧
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → IsHorizontalACCurveOn Ω ψ η t₁ t₂
theorem isHorizontalOnInterval_def (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsHorizontalOnInterval Ω ψ η I =
      (I.Nonempty ∧ OrdConnected I ∧ (∀ t ∈ I, η t ∈ cylinderOpens Ω) ∧
        ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → IsHorizontalACCurveOn Ω ψ η t₁ t₂) := by rfl
@[simp, grind =] theorem isHorizontalOnInterval_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsHorizontalOnInterval Ω ψ η I ↔
      I.Nonempty ∧ OrdConnected I ∧ (∀ t ∈ I, η t ∈ cylinderOpens Ω) ∧
        ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → IsHorizontalACCurveOn Ω ψ η t₁ t₂ := by rfl

omit Ω ψ in
/-- On a compact interval `[t₁, t₂]` with `t₁ ≤ t₂`, `IsHorizontalOnInterval` is equivalent to
`IsHorizontalACCurveOn`. -/
theorem isHorizontalOnInterval_Icc_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    IsHorizontalOnInterval Ω ψ η (Icc t₁ t₂) ↔ IsHorizontalACCurveOn Ω ψ η t₁ t₂ :=
  ⟨fun h ↦ h.2.2.2 t₁ ⟨le_rfl, hle⟩ t₂ ⟨hle, le_rfl⟩ hle,
    fun h ↦ ⟨nonempty_Icc.mpr hle, ordConnected_Icc, h.2.1,
      fun _ hs₁ _ hs₂ hs ↦ h.mono hs₁.1 hs hs₂.2⟩⟩

omit Ω ψ in
/-- Restriction of `IsHorizontalOnInterval` to any nonempty order-connected subinterval `J ⊆ I`. -/
theorem IsHorizontalOnInterval.mono {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {I J : Set ℝ} (h : IsHorizontalOnInterval Ω ψ η I)
    (hne : J.Nonempty) (hord : OrdConnected J) (hJI : J ⊆ I) :
    IsHorizontalOnInterval Ω ψ η J :=
  ⟨hne, hord, fun t ht ↦ h.2.2.1 t (hJI ht),
    fun t₁ ht₁ t₂ ht₂ hle ↦ h.2.2.2 t₁ (hJI ht₁) t₂ (hJI ht₂) hle⟩

/-- A curve `w : [0, τ] → M` is a competing curve for `η|_{[T₁, T₂]}` if `0 ≤ τ`, `w` is a
horizontal AC curve on `[0, τ]`, `w(0) = η(T₁)`, and `w(τ) = η(T₂)`. -/
def IsCompetingCurveFor (η : ℝ → ℝ × ℝ × ℝ) (T₁ T₂ : ℝ) (w : ℝ → ℝ × ℝ × ℝ) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ IsHorizontalACCurveOn Ω ψ w 0 τ ∧ w 0 = η T₁ ∧ w τ = η T₂
theorem isCompetingCurveFor_def (η : ℝ → ℝ × ℝ × ℝ) (T₁ T₂ : ℝ) (w : ℝ → ℝ × ℝ × ℝ) (τ : ℝ) :
    IsCompetingCurveFor Ω ψ η T₁ T₂ w τ =
      (0 ≤ τ ∧ IsHorizontalACCurveOn Ω ψ w 0 τ ∧ w 0 = η T₁ ∧ w τ = η T₂) := by rfl
@[simp, grind =] theorem isCompetingCurveFor_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {T₁ T₂ : ℝ} {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} :
    IsCompetingCurveFor Ω ψ η T₁ T₂ w τ ↔
      0 ≤ τ ∧ IsHorizontalACCurveOn Ω ψ w 0 τ ∧ w 0 = η T₁ ∧ w τ = η T₂ := by rfl

/-- An `L²`-controlled competing curve `w : [0, τ] → M` for `η|_{[T₁, T₂]}`. -/
def IsL2CompetingCurveFor (η : ℝ → ℝ × ℝ × ℝ) (T₁ T₂ : ℝ) (w : ℝ → ℝ × ℝ × ℝ) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ IsL2HorizontalCurveOn Ω ψ w 0 τ ∧ w 0 = η T₁ ∧ w τ = η T₂
theorem isL2CompetingCurveFor_def (η : ℝ → ℝ × ℝ × ℝ) (T₁ T₂ : ℝ) (w : ℝ → ℝ × ℝ × ℝ) (τ : ℝ) :
    IsL2CompetingCurveFor Ω ψ η T₁ T₂ w τ =
      (0 ≤ τ ∧ IsL2HorizontalCurveOn Ω ψ w 0 τ ∧ w 0 = η T₁ ∧ w τ = η T₂) := by rfl
@[simp, grind =] theorem isL2CompetingCurveFor_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {T₁ T₂ : ℝ} {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} :
    IsL2CompetingCurveFor Ω ψ η T₁ T₂ w τ ↔
      0 ≤ τ ∧ IsL2HorizontalCurveOn Ω ψ w 0 τ ∧ w 0 = η T₁ ∧ w τ = η T₂ := by rfl

omit Ω ψ in
/-- Every `L²` competing curve is an AC competing curve. -/
theorem IsL2CompetingCurveFor.isCompetingCurveFor {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {T₁ T₂ : ℝ} {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (h : IsL2CompetingCurveFor Ω ψ η T₁ T₂ w τ) : IsCompetingCurveFor Ω ψ η T₁ T₂ w τ :=
  ⟨h.1, h.2.1.isHorizontalACCurveOn, h.2.2⟩

end CurvesAndControls

end Papers.arxiv_2505_11284
