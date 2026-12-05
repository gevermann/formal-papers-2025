module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Shen, Simon Levin, Denis D.
   Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and
   timescale separation", arXiv:2505.01149 (v1), https://arxiv.org/abs/2505.01149v1, DOI:
   https://doi.org/10.1007/s00285-026-02363-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for the Spatial and Nonspatial FGBA Forest-Savanna Model

This module defines the canonical state spaces, sigmoidal flammability functions, periodic torus
geometry and normalized Gaussian spreading kernels, invariant ecological regions, and mean-field
vector fields for the FGBA forest-savanna model (`arXiv:2505.01149v1`, Sections 2 and 3).

## Main declarations

* `LandCover`: four-state vegetation/fire cover type (`forest`, `grass`, `burning`, `ash`) with
  `Fintype`, `DecidableEq`, `MeasurableSpace`, and `landCoverEquivFinFour : LandCover ≃ Fin 4`.
* `sigmoidFlammability`: smooth sigmoidal flammability `a + (b - a) / (1 + exp (-(x - θ) / s))`,
  with smoothness, explicit derivative, monotonicity, positivity, and Heaviside step limit.
* `TorusSquare`, `periodicSqDist`, `gaussianKernel`, `periodicGaussianKernel`,
  `integral_gaussianKernel_eq_one`: periodic square torus domain and normalized 2D Gaussian kernel.
* `gbaTriangle`, `fgbaTetrahedron`: ecologically relevant invariant polytopes for the 2D GBA
  (`G, B`) and 3D FGBA (`F, G, B`) reduced systems.
* `gbaField2`, `gbaIn3Field`, `fgbaField3`, `mfField4`, `gbaEquilibriumCurveF`: vector fields
  for the GBA subsystem, reduced FGBA system, full 4D mean-field ODE system, and equilibrium curve
  `\mathcal{F}(G)`.

## Source correspondence

* `arxiv_plain_version.tex` (`arXiv:2505.01149v1`):
  - Section 2.1 (`\label{sec.model}`, Table `\ref{tab:neighbor}`, `\eqref{eqn:W_normalization}`):
    `LandCover`, `sigmoidFlammability`, `TorusSquare`, `periodicSqDist`, `gaussianKernel`,
    `periodicGaussianKernel`, `integral_gaussianKernel_eq_one`.
  - Section 2.2 (`\label{sec.mean_field}`, Eq. `\eqref{eqn:mf}`): `mfField4`.
  - Section 3.1 (`\label{sec.nonspatial_model}`, Eq. `\eqref{eqn:GB}`, Proposition 1):
    `gbaField2`, `gbaIn3Field`, `gbaTriangle`, `gbaEquilibriumCurveF`.
  - Section 3.2 (Eqs. `\eqref{eqn:FGBA_F}`-`\eqref{eqn:FGBA_B}`):
    `fgbaField3`, `fgbaTetrahedron`.

## Formalization Notes

* Section 2.1 (lines 198-201) writes the periodic squared distance with prefactor `L / (2 * π)`
  instead of `(L / (2 * π)) ^ 2` and argument range `[0, 2π)` instead of `(-π, π]`. Here
  `periodicSqDist` uses the canonical symmetric metric on `AddCircle L × AddCircle L`.
-/

public section

namespace Papers.arxiv_2505_01149

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### 1. Land Cover States -/

/-- The four vegetation and fire states of the FGBA model: forest (`F`), grass (`G`), burning
(`B`), and ash (`A`). -/
inductive LandCover : Type
  | forest
  | grass
  | burning
  | ash
  deriving DecidableEq, Inhabited

instance : Fintype LandCover where
  elems := {.forest, .grass, .burning, .ash}
  complete x := by cases x <;> simp

instance : MeasurableSpace LandCover := ⊤

instance : MeasurableSingletonClass LandCover := ⟨fun _ ↦ trivial⟩

/-- Explicit equivalence between `LandCover` and `Fin 4`. -/
def landCoverEquivFinFour : LandCover ≃ Fin 4 where
  toFun
    | .forest => 0
    | .grass => 1
    | .burning => 2
    | .ash => 3
  invFun
    | 0 => .forest
    | 1 => .grass
    | 2 => .burning
    | 3 => .ash
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem card_landCover : Fintype.card LandCover = 4 := by rfl

/-! ### 2. Sigmoidal Flammability Functions -/

/-- Sigmoidal flammability function `a + (b - a) / (1 + Real.exp (-(x - θ) / s))` interpolating
between baseline `a` and pure-grassland limit `b` around percolation threshold `θ` with width
`s`. -/
noncomputable def sigmoidFlammability (a b θ s x : ℝ) : ℝ :=
  a + (b - a) / (1 + Real.exp (-(x - θ) / s))

theorem sigmoidFlammability_def (a b θ s x : ℝ) :
    sigmoidFlammability a b θ s x = a + (b - a) / (1 + Real.exp (-(x - θ) / s)) := by rfl

@[simp] theorem sigmoidFlammability_apply (a b θ s x : ℝ) :
    sigmoidFlammability a b θ s x = a + (b - a) / (1 + Real.exp (-(x - θ) / s)) := by rfl

/-- For `s ≠ 0`, `sigmoidFlammability a b θ s` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_sigmoidFlammability (a b θ : ℝ) {s : ℝ} :
    ContDiff ℝ ⊤ (sigmoidFlammability a b θ s) := by
  have hden : ∀ x : ℝ, 1 + Real.exp (-(x - θ) / s) ≠ 0 := fun x ↦ by positivity
  unfold sigmoidFlammability
  fun_prop (disch := exact hden)

/-- Explicit derivative of `sigmoidFlammability a b θ s` when `s ≠ 0`. -/
theorem hasDerivAt_sigmoidFlammability (a b θ : ℝ) {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (sigmoidFlammability a b θ s)
      ((b - a) / s * Real.exp (-(x - θ) / s) / (1 + Real.exp (-(x - θ) / s)) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -(y - θ) / s) (-1 / s) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - θ) 1 x := (hasDerivAt_id x).sub_const θ
    simpa [neg_div] using h1.neg.div_const s
  have hexp : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-(y - θ) / s))
      (Real.exp (-(x - θ) / s) * (-1 / s)) x := by
    simpa only [zero_add] using (hasDerivAt_const x (1 : ℝ)).fun_add hlin.exp
  have hden : 1 + Real.exp (-(x - θ) / s) ≠ 0 := by positivity
  have hdiv := (hasDerivAt_const x (b - a)).div hexp hden
  have hfull := (hasDerivAt_const x a).fun_add hdiv
  refine hfull.congr_deriv ?_
  field_simp [hs]
  ring

/-- When `a ≤ b` and `0 < s`, `sigmoidFlammability a b θ s` is monotone nondecreasing. -/
theorem monotone_sigmoidFlammability {a b : ℝ} (hab : a ≤ b) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    Monotone (sigmoidFlammability a b θ s) := by
  intro x y hxy
  rw [sigmoidFlammability_apply, sigmoidFlammability_apply]
  have hexp : Real.exp (-(y - θ) / s) ≤ Real.exp (-(x - θ) / s) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  gcongr

/-- Lower and upper bounds `a ≤ Φ x ≤ b` for `a ≤ b`. -/
theorem sigmoidFlammability_mem_Icc {a b : ℝ} (hab : a ≤ b) (θ s x : ℝ) :
    sigmoidFlammability a b θ s x ∈ Icc a b := by
  rw [sigmoidFlammability_apply, mem_Icc]
  have hexp : 0 < Real.exp (-(x - θ) / s) := Real.exp_pos _
  have hden : 1 ≤ 1 + Real.exp (-(x - θ) / s) := by linarith
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (b - a) / (1 + Real.exp (-(x - θ) / s)) := by positivity
    linarith
  · have hle : (b - a) / (1 + Real.exp (-(x - θ) / s)) ≤ b - a :=
      div_le_self (sub_nonneg.mpr hab) hden
    linarith

/-- Strict bounds `a < Φ x < b` whenever `a < b`. -/
theorem sigmoidFlammability_mem_Ioo {a b : ℝ} (hab : a < b) (θ s x : ℝ) :
    sigmoidFlammability a b θ s x ∈ Ioo a b := by
  rw [sigmoidFlammability_apply, mem_Ioo]
  have hexp : 0 < Real.exp (-(x - θ) / s) := Real.exp_pos _
  have hden_pos : 0 < 1 + Real.exp (-(x - θ) / s) := by positivity
  have hden_gt : 1 < 1 + Real.exp (-(x - θ) / s) := by linarith
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (b - a) / (1 + Real.exp (-(x - θ) / s)) := div_pos (sub_pos.mpr hab) hden_pos
    linarith
  · have hlt : (b - a) / (1 + Real.exp (-(x - θ) / s)) < b - a :=
      div_lt_self (sub_pos.mpr hab) hden_gt
    linarith

/-- Strict positivity of `sigmoidFlammability a b θ s x` when `0 < a ≤ b`. -/
theorem sigmoidFlammability_pos_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (θ s x : ℝ) :
    0 < sigmoidFlammability a b θ s x :=
  lt_of_lt_of_le ha (sigmoidFlammability_mem_Icc hab θ s x).1

/-- Strict positivity of `sigmoidFlammability a b θ s x` when `0 ≤ a < b`. -/
theorem sigmoidFlammability_pos_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (θ s x : ℝ) :
    0 < sigmoidFlammability a b θ s x :=
  lt_of_le_of_lt ha (sigmoidFlammability_mem_Ioo hab θ s x).1

/-- Heaviside step-function limit of `sigmoidFlammability a b θ s x` as `s → 0⁺`: for `x < θ` the
limit is `a`, for `θ < x` the limit is `b`, and at `x = θ` the value is `(a + b) / 2`. -/
theorem tendsto_sigmoidFlammability_lt (a b θ : ℝ) {x : ℝ} (hx : x < θ) :
    Tendsto (fun s ↦ sigmoidFlammability a b θ s x) (𝓝[>] 0) (𝓝 a) := by
  have hneg : 0 < -(x - θ) := by linarith
  have hdiv : Tendsto (fun s : ℝ ↦ -(x - θ) / s) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hneg tendsto_inv_nhdsGT_zero
  have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-(x - θ) / s)) (𝓝[>] 0) atTop := by
    rw [← Function.comp_def]
    exact Real.tendsto_exp_atTop.comp hdiv
  have hexp : Tendsto (fun s : ℝ ↦ 1 + Real.exp (-(x - θ) / s)) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left (𝓝[>] 0) (1 : ℝ) hexp0
  have hfrac : Tendsto (fun s : ℝ ↦ (b - a) / (1 + Real.exp (-(x - θ) / s))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hexp
  simpa only [sigmoidFlammability_apply, add_zero] using hfrac.const_add a

theorem tendsto_sigmoidFlammability_gt (a b θ : ℝ) {x : ℝ} (hx : θ < x) :
    Tendsto (fun s ↦ sigmoidFlammability a b θ s x) (𝓝[>] 0) (𝓝 b) := by
  have hneg : -(x - θ) < 0 := by linarith
  have hdiv : Tendsto (fun s : ℝ ↦ -(x - θ) / s) (𝓝[>] 0) atBot :=
    Tendsto.const_mul_atTop_of_neg hneg tendsto_inv_nhdsGT_zero
  have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-(x - θ) / s)) (𝓝[>] 0) (𝓝 0) := by
    rw [← Function.comp_def]
    exact Real.tendsto_exp_atBot.comp hdiv
  have hexp : Tendsto (fun s : ℝ ↦ 1 + Real.exp (-(x - θ) / s)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using hexp0.const_add (1 : ℝ)
  have hfrac : Tendsto (fun s : ℝ ↦ (b - a) / (1 + Real.exp (-(x - θ) / s))) (𝓝[>] 0)
      (𝓝 (b - a)) := by
    simpa only [div_eq_mul_inv, inv_one, mul_one] using (hexp.inv₀ one_ne_zero).const_mul (b - a)
  simpa only [sigmoidFlammability_apply, add_sub_cancel] using hfrac.const_add a

theorem sigmoidFlammability_threshold (a b θ s : ℝ) :
    sigmoidFlammability a b θ s θ = (a + b) / 2 := by
  rw [sigmoidFlammability_apply, sub_self, neg_zero, zero_div, Real.exp_zero]
  ring

/-! ### 3. Periodic Torus Geometry and Gaussian Spreading Kernels -/

/-- Two-dimensional periodic square domain `[0, L] × [0, L]` modeled as `AddCircle L × AddCircle L`.
-/
abbrev TorusSquare (L : ℝ) : Type := AddCircle L × AddCircle L

/-- Squared geodesic distance on `TorusSquare L`. -/
noncomputable def periodicSqDist (L : ℝ) (r s : TorusSquare L) : ℝ :=
  dist r.1 s.1 ^ 2 + dist r.2 s.2 ^ 2

theorem periodicSqDist_def (L : ℝ) (r s : TorusSquare L) :
    periodicSqDist L r s = dist r.1 s.1 ^ 2 + dist r.2 s.2 ^ 2 := by rfl

theorem periodicSqDist_nonneg (L : ℝ) (r s : TorusSquare L) : 0 ≤ periodicSqDist L r s := by
  rw [periodicSqDist_def]; positivity

theorem periodicSqDist_comm (L : ℝ) (r s : TorusSquare L) :
    periodicSqDist L r s = periodicSqDist L s r := by
  rw [periodicSqDist_def, periodicSqDist_def, dist_comm r.1 s.1, dist_comm r.2 s.2]

/-- Normalized 2D Gaussian spreading kernel on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gaussianKernel (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianKernel_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernel σ x = (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := by rfl

theorem gaussianKernel_nonneg (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ gaussianKernel σ x := by
  rw [gaussianKernel_def]; positivity

/-- Normalized 2D periodic Gaussian spreading kernel on `TorusSquare L`. -/
noncomputable def periodicGaussianKernel (L σ : ℝ) (r s : TorusSquare L) : ℝ :=
  (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-periodicSqDist L r s / (2 * σ ^ 2))

theorem periodicGaussianKernel_def (L σ : ℝ) (r s : TorusSquare L) :
    periodicGaussianKernel L σ r s =
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-periodicSqDist L r s / (2 * σ ^ 2)) := by rfl

theorem periodicGaussianKernel_nonneg (L σ : ℝ) (r s : TorusSquare L) :
    0 ≤ periodicGaussianKernel L σ r s := by
  rw [periodicGaussianKernel_def]; positivity

/-- Eq. `\eqref{eqn:W_normalization}`: the 2D Gaussian kernel `gaussianKernel σ` integrates to `1`
over `EuclideanSpace ℝ (Fin 2)` for every `σ > 0`. -/
theorem integral_gaussianKernel_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), gaussianKernel σ x = 1 := by
  let b : ℝ := (2 * σ ^ 2)⁻¹
  have hb : 0 < b := by positivity
  have hpi :
      ∫ x : EuclideanSpace ℝ (Fin 2), gaussianKernel σ x =
        (2 * Real.pi * σ ^ 2)⁻¹ *
          ∫ y : Fin 2 → ℝ, Real.exp (-b * (y 0 ^ 2 + y 1 ^ 2)) := by
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.integral_comp']
    dsimp [gaussianKernel]
    rw [integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hnorm : ‖WithLp.toLp 2 y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hnorm, show -(y 0 ^ 2 + y 1 ^ 2) / (2 * σ ^ 2) = -b * (y 0 ^ 2 + y 1 ^ 2) by
      dsimp [b]; ring]
  have hprod :
      (∫ y : Fin 2 → ℝ, Real.exp (-b * (y 0 ^ 2 + y 1 ^ 2))) =
        ∫ p : ℝ × ℝ, Real.exp (-b * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2) := by
    rw [← (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have h0 : (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm p 0 = p.1 := rfl
    have h1 : (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm p 1 = p.2 := rfl
    rw [h0, h1, show -b * (p.1 ^ 2 + p.2 ^ 2) = -b * p.1 ^ 2 + -b * p.2 ^ 2 by ring,
      Real.exp_add]
  have h1d : ∫ x : ℝ, Real.exp (-b * x ^ 2) = √(Real.pi / b) := integral_gaussian b
  have hmul :
      ∫ p : ℝ × ℝ, Real.exp (-b * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2) =
        (∫ x : ℝ, Real.exp (-b * x ^ 2)) * (∫ y : ℝ, Real.exp (-b * y ^ 2)) :=
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
  rw [hpi, hprod, hmul, h1d, ← sq, Real.sq_sqrt (div_nonneg Real.pi_nonneg hb.le)]
  dsimp [b]
  field_simp [Real.pi_ne_zero, hσ.ne']

/-! ### 4. Invariant Ecological Regions and Mean-Field Vector Fields -/

/-- Ecologically relevant closed triangle `{(G, B) | G ≥ 0, B ≥ 0, G + B ≤ 1}` for the 2D GBA
subsystem `\eqref{eqn:GB}`. -/
def gbaTriangle : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

theorem gbaTriangle_def :
    gbaTriangle = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by rfl

@[simp] theorem mem_gbaTriangle_iff {x : Fin 2 → ℝ} :
    x ∈ gbaTriangle ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by rfl

/-- Ecologically relevant closed tetrahedron `{(F, G, B) | F ≥ 0, G ≥ 0, B ≥ 0, F + G + B ≤ 1}`
for the 3D reduced FGBA system `\eqref{eqn:FGBA_F}`-`\eqref{eqn:FGBA_B}`. -/
def fgbaTetrahedron : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1}

theorem fgbaTetrahedron_def :
    fgbaTetrahedron =
      {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1} := by rfl

@[simp] theorem mem_fgbaTetrahedron_iff {x : Fin 3 → ℝ} :
    x ∈ fgbaTetrahedron ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1 := by rfl

/-- Auxiliary curve `\mathcal{F}(G) = (1 - G) * (γ * q / (γ + q)) * (1 / G - βG / q)` governing
GBA steady states via `\mathcal{F}(\overline{G}) = \Phi_G(\overline{G})`. -/
noncomputable def gbaEquilibriumCurveF (γ q βG G : ℝ) : ℝ :=
  (1 - G) * (γ * q / (γ + q)) * (1 / G - βG / q)

theorem gbaEquilibriumCurveF_def (γ q βG G : ℝ) :
    gbaEquilibriumCurveF γ q βG G = (1 - G) * (γ * q / (γ + q)) * (1 / G - βG / q) := by rfl

@[simp] theorem gbaEquilibriumCurveF_apply (γ q βG G : ℝ) :
    gbaEquilibriumCurveF γ q βG G = (1 - G) * (γ * q / (γ + q)) * (1 / G - βG / q) := by rfl

/-- Vector field for the 2D GBA subsystem `\eqref{eqn:GB}` in `(G, B)` coordinates. -/
noncomputable def gbaField2 (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => γ * (1 - x 0 - x 1) - ΦG (x 0) * x 0 - βG * x 1 * x 0
  | 1 => ΦG (x 0) * x 0 + βG * x 0 * x 1 - q * x 1

theorem gbaField2_def (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : Fin 2 → ℝ) :
    gbaField2 γ q βG ΦG x =
      ![γ * (1 - x 0 - x 1) - ΦG (x 0) * x 0 - βG * x 1 * x 0,
        ΦG (x 0) * x 0 + βG * x 0 * x 1 - q * x 1] := by
  ext i; fin_cases i <;> rfl

@[simp] theorem gbaField2_zero (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : Fin 2 → ℝ) :
    gbaField2 γ q βG ΦG x 0 = γ * (1 - x 0 - x 1) - ΦG (x 0) * x 0 - βG * x 1 * x 0 := by rfl

@[simp] theorem gbaField2_one (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : Fin 2 → ℝ) :
    gbaField2 γ q βG ΦG x 1 = ΦG (x 0) * x 0 + βG * x 0 * x 1 - q * x 1 := by rfl

/-- Full 3-compartment `(G, B, A)` embedding of the GBA subsystem on `EuclideanSpace ℝ (Fin 3)`,
used for simplex invariance via `ODE.mem_massSimplex_of_inward_conservative`. -/
noncomputable def gbaIn3Field (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i with
    | 0 => γ * x 2 - ΦG (x 0) * x 0 - βG * x 1 * x 0
    | 1 => ΦG (x 0) * x 0 + βG * x 0 * x 1 - q * x 1
    | 2 => q * x 1 - γ * x 2

theorem gbaIn3Field_def (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gbaIn3Field γ q βG ΦG x =
      WithLp.toLp 2 ![γ * x 2 - ΦG (x 0) * x 0 - βG * x 1 * x 0,
        ΦG (x 0) * x 0 + βG * x 0 * x 1 - q * x 1, q * x 1 - γ * x 2] := by
  ext i; fin_cases i <;> rfl

@[simp] theorem gbaIn3Field_zero (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gbaIn3Field γ q βG ΦG x 0 = γ * x 2 - ΦG (x 0) * x 0 - βG * x 1 * x 0 := by rfl

@[simp] theorem gbaIn3Field_one (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gbaIn3Field γ q βG ΦG x 1 = ΦG (x 0) * x 0 + βG * x 0 * x 1 - q * x 1 := by rfl

@[simp] theorem gbaIn3Field_two (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gbaIn3Field γ q βG ΦG x 2 = q * x 1 - γ * x 2 := by rfl

/-- Vector field for the 3D reduced FGBA system `\eqref{eqn:FGBA_F}`-`\eqref{eqn:FGBA_B}` in
`(F, G, B)` coordinates with `A = 1 - F - G - B`. -/
noncomputable def fgbaField3 (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ
  | 0 => (φG * x 1 + φA * (1 - x 0 - x 1 - x 2)) * x 0 - βF * x 2 * x 0 -
      ΦF (x 1) * x 0 - μ * x 0
  | 1 => γ * (1 - x 0 - x 1 - x 2) + μ * x 0 - φG * x 0 * x 1 - ΦG (x 1) * x 1 -
      βG * x 2 * x 1
  | 2 => ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2

theorem fgbaField3_def (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (x : Fin 3 → ℝ) :
    fgbaField3 φG φA βF βG μ q γ ΦG ΦF x =
      ![(φG * x 1 + φA * (1 - x 0 - x 1 - x 2)) * x 0 - βF * x 2 * x 0 -
          ΦF (x 1) * x 0 - μ * x 0,
        γ * (1 - x 0 - x 1 - x 2) + μ * x 0 - φG * x 0 * x 1 - ΦG (x 1) * x 1 -
          βG * x 2 * x 1,
        ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2] := by
  ext i; fin_cases i <;> rfl

@[simp] theorem fgbaField3_zero (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (x : Fin 3 → ℝ) :
    fgbaField3 φG φA βF βG μ q γ ΦG ΦF x 0 =
      (φG * x 1 + φA * (1 - x 0 - x 1 - x 2)) * x 0 - βF * x 2 * x 0 -
        ΦF (x 1) * x 0 - μ * x 0 := by rfl

@[simp] theorem fgbaField3_one (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (x : Fin 3 → ℝ) :
    fgbaField3 φG φA βF βG μ q γ ΦG ΦF x 1 =
      γ * (1 - x 0 - x 1 - x 2) + μ * x 0 - φG * x 0 * x 1 - ΦG (x 1) * x 1 -
        βG * x 2 * x 1 := by rfl

@[simp] theorem fgbaField3_two (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (x : Fin 3 → ℝ) :
    fgbaField3 φG φA βF βG μ q γ ΦG ΦF x 2 =
      ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2 := by rfl

/-- Vector field for the full 4D nonspatial mean-field FGBA ODE `\eqref{eqn:mf}` in
`(F, G, B, A)` coordinates on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def mfField4 (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦
    match i with
    | 0 => (φG * x 1 + φA * x 3) * x 0 - βF * x 2 * x 0 - ΦF (x 1) * x 0 - μ * x 0
    | 1 => γ * x 3 + μ * x 0 - φG * x 0 * x 1 - ΦG (x 1) * x 1 - βG * x 2 * x 1
    | 2 => ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2
    | 3 => q * x 2 - γ * x 3 - φA * x 0 * x 3

theorem mfField4_def (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mfField4 φG φA βF βG μ q γ ΦG ΦF x =
      WithLp.toLp 2
        ![(φG * x 1 + φA * x 3) * x 0 - βF * x 2 * x 0 - ΦF (x 1) * x 0 - μ * x 0,
          γ * x 3 + μ * x 0 - φG * x 0 * x 1 - ΦG (x 1) * x 1 - βG * x 2 * x 1,
          ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2,
          q * x 2 - γ * x 3 - φA * x 0 * x 3] := by
  ext i; fin_cases i <;> rfl

@[simp] theorem mfField4_zero (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mfField4 φG φA βF βG μ q γ ΦG ΦF x 0 =
      (φG * x 1 + φA * x 3) * x 0 - βF * x 2 * x 0 - ΦF (x 1) * x 0 - μ * x 0 := by rfl

@[simp] theorem mfField4_one (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mfField4 φG φA βF βG μ q γ ΦG ΦF x 1 =
      γ * x 3 + μ * x 0 - φG * x 0 * x 1 - ΦG (x 1) * x 1 - βG * x 2 * x 1 := by rfl

@[simp] theorem mfField4_two (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mfField4 φG φA βF βG μ q γ ΦG ΦF x 2 =
      ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2 := by rfl

@[simp] theorem mfField4_three (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mfField4 φG φA βF βG μ q γ ΦG ΦF x 3 = q * x 2 - γ * x 3 - φA * x 0 * x 3 := by rfl

/-- Total mass conservation identity for `mfField4`: the sum of the four rate coordinates vanishes
identically everywhere on `ℝ⁴`. -/
theorem mfField4_sum_eq_zero (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, mfField4 φG φA βF βG μ q γ ΦG ΦF x i = 0 := by
  rw [Fin.sum_univ_four, mfField4_zero, mfField4_one, mfField4_two, mfField4_three]
  ring

/-- Total mass conservation identity for `gbaIn3Field`: the sum of the three rate coordinates
vanishes identically everywhere on `ℝ³`. -/
theorem gbaIn3Field_sum_eq_zero (γ q βG : ℝ) (ΦG : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, gbaIn3Field γ q βG ΦG x i = 0 := by
  rw [Fin.sum_univ_three, gbaIn3Field_zero, gbaIn3Field_one, gbaIn3Field_two]
  ring

end Papers.arxiv_2505_01149
