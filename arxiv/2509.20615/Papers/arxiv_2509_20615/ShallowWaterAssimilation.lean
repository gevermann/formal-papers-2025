module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya, Varuni Katti Sastry, and
Vishwas Rao, "Latent Twins", arXiv:2509.20615 (v1), https://arxiv.org/abs/2509.20615. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2509_20615.ODEBenchmarks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Latent Twins: Shallow Water Equations and Variational Data Assimilation

This module formalizes the shallow water equations benchmark, conservative centered
finite-difference discretizations (both periodic and reflective-wall Cartesian grids),
noisy-observation latent-space inference guarantees, and strong-constraint 4D-Var variational data
assimilation theory from Section 4.2 and Appendix B of Chung et al., *"Latent Twins"*
(`arXiv:2509.20615v1`), under standard Lean axioms:

1. **Shallow Water Benchmark & Initial Conditions**: geophysical parameters (`sweGravity` ..
   `sweSigma`), `coriolisBetaPlane`, parameter validity `sweBenchmarkParams_valid`, and Gaussian
   initial elevation `sweGaussianHeight` with positivity, total-depth bounds, unit peak
   `sweGaussianHeight_self`, and strict off-center decay `sweGaussianHeight_lt_one_of_ne`
   (`σ ≠ 0`).
2. **Conservative Semi-Discrete Shallow Water Equations**: periodic grid operators `centeredDiff1`
   and `centeredDiff2` on `ZMod N × ZMod N` alongside reflective-wall Cartesian operators
   `centeredDiffNeumann1`, `centeredDiffNeumann2`, `centeredDiffReflect1`, and
   `centeredDiffReflect2` on `Fin N × Fin N` (enforcing homogeneous Neumann boundary conditions on
   `η` and zero normal velocity at the four walls), summation-by-parts skew-adjointness, exact
   discrete mass conservation for both linearized and partially nonlinear continuity equations
   (`sweDiscrete_mass_conserved`, `sweNonlinear_mass_conserved`,
   `sweReflective_nonlinear_mass_conserved`), exact linearized discrete energy conservation
   (`sweDiscrete_energy_conserved`, `sweReflective_energy_conserved`), harmonic-wave non-degeneracy
   `centeredDiff1_nondegenerate` (`Δx ≠ 0`), and non-stationary standing-wave witness
   `sweDiscrete_standingWave_witness`.
3. **Noisy-Observation Latent Inference & 4D-Var**: observation-space reconstruction bound
   `latent_noisy_inference_obs_bound`, quadratic cost `fourDVarCost` and Hessian `fourDVarHessian`,
   nonnegativity, global minimizer existence `fourDVar_exists_global_minimizer` for general
   nonlinear continuous `P` and `Φ`, positive definiteness, exact second-order expansion, unique
   global minimizer `fourDVar_unique_global_minimizer` for linear observation/flow operators, and
   concrete 2D witness `fourDVar_twoDim_witness` on `linearFlow (harmonicMatrix 1)`.

## Main declarations

- `Papers.arxiv_2509_20615.sweGravity`, `sweMeanDepth`, `sweCoriolisF0`, `sweCoriolisBeta`,
  `sweDomainHalfWidth`, `sweSigma`, `coriolisBetaPlane`, `sweBenchmarkParams_valid`.
- `Papers.arxiv_2509_20615.sweGaussianHeight`, `sweGaussianHeight_self`,
  `sweGaussianHeight_lt_one_of_ne`, `sweGaussianHeight_bounds`.
- `Papers.arxiv_2509_20615.centeredDiff1`, `centeredDiff2`, `centeredDiffNeumann1`,
  `centeredDiffNeumann2`, `centeredDiffReflect1`, `centeredDiffReflect2`, `sweDiscreteMass`,
  `sweDiscreteEnergy`, `sweReflectiveMass`, `sweReflectiveEnergy`, `centeredDiff1_skew`,
  `centeredDiff2_skew`, `centeredDiffReflect1_skew`, `centeredDiffReflect2_skew`,
  `sweDiscrete_mass_conserved`, `sweNonlinear_mass_conserved`, `sweDiscrete_energy_conserved`,
  `sweReflective_nonlinear_mass_conserved`, `sweReflective_energy_conserved`,
  `centeredDiff1_nondegenerate`, `sweDiscrete_standingWave_witness`.
- `Papers.arxiv_2509_20615.latent_noisy_inference_obs_bound`, `fourDVarCost`, `fourDVarHessian`,
  `fourDVarCost_nonneg`, `fourDVar_exists_global_minimizer`, `fourDVarHessian_posDef`,
  `fourDVarCost_linear_quadratic_expansion`, `fourDVar_unique_global_minimizer`,
  `fourDVar_twoDim_witness`.

## Source correspondence

- `main.tex` (`arXiv:2509.20615v1`):
  - Section 4.2 & Appendix B, `\label{eq:swe_initial}` (lines 821–840, 1022–1048, 1092):
    `sweGravity`, `sweMeanDepth`, `sweCoriolisF0`, `sweCoriolisBeta`, `sweDomainHalfWidth`,
    `sweSigma`, `coriolisBetaPlane`, `sweBenchmarkParams_valid`, `sweGaussianHeight`,
    `sweGaussianHeight_self`, `sweGaussianHeight_lt_one_of_ne`, `sweGaussianHeight_bounds`,
    `centeredDiff1`, `centeredDiff2`, `centeredDiffNeumann1`, `centeredDiffNeumann2`,
    `centeredDiffReflect1`, `centeredDiffReflect2`, `sweDiscreteMass`, `sweDiscreteEnergy`,
    `sweReflectiveMass`, `sweReflectiveEnergy`, `centeredDiff1_skew`, `centeredDiff2_skew`,
    `centeredDiffReflect1_skew`, `centeredDiffReflect2_skew`, `sweDiscrete_mass_conserved`,
    `sweNonlinear_mass_conserved`, `sweDiscrete_energy_conserved`,
    `sweReflective_nonlinear_mass_conserved`, `sweReflective_energy_conserved`,
    `centeredDiff1_nondegenerate`, `sweDiscrete_standingWave_witness`.
  - Section 4.2 & Appendix B, `\label{eq:swe-4dvar}` (lines 882–886, 1070–1090):
    `latent_noisy_inference_obs_bound`, `fourDVarCost`, `fourDVarHessian`, `fourDVarCost_nonneg`,
    `fourDVar_exists_global_minimizer`, `fourDVarHessian_posDef`,
    `fourDVarCost_linear_quadratic_expansion`, `fourDVar_unique_global_minimizer`,
    `fourDVar_twoDim_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_20615

open Set
open scoped BigOperators Matrix

/-! ### 1. Mean-Value and Matrix Helpers -/

private theorem nonpos_of_hasDerivWithinAt_nonpos_Icc {g g' : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt g (g' t) (Set.Icc t₁ t₂) t)
    (hg' : ∀ t ∈ Set.Icc t₁ t₂, g' t ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    g t ≤ g t₁ := by
  have hcont : ContinuousOn g (Set.Icc t₁ t₂) := fun s hs ↦ (hg s hs).continuousWithinAt
  have hint : ∀ s ∈ interior (Set.Icc t₁ t₂),
      HasDerivWithinAt g (g' s) (interior (Set.Icc t₁ t₂)) s :=
    fun s hs ↦ (hg s (interior_subset hs)).mono interior_subset
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) hcont hint
    (fun s hs ↦ hg' s (interior_subset hs)) ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

private theorem nonneg_of_hasDerivWithinAt_nonneg_Icc {g g' : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt g (g' t) (Set.Icc t₁ t₂) t)
    (hg' : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ g' t) {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    g t₁ ≤ g t := by
  have h := nonpos_of_hasDerivWithinAt_nonpos_Icc (g := fun s ↦ -g s) (g' := fun s ↦ -g' s)
    (fun s hs ↦ (hg s hs).neg) (fun s hs ↦ neg_nonpos.2 (hg' s hs)) ht
  linarith

private theorem eq_of_hasDerivWithinAt_zero_Icc {g : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt g 0 (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) : g t = g t₁ :=
  le_antisymm (nonpos_of_hasDerivWithinAt_nonpos_Icc hg (fun _ _ ↦ le_rfl) ht)
    (nonneg_of_hasDerivWithinAt_nonneg_Icc hg (fun _ _ ↦ le_rfl) ht)

private theorem posDef_one_fin {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

/-! ### 2. Shallow Water Equations and Conservative Finite Differences -/

section ShallowWaterEquations

/-- Benchmark gravitational acceleration `g = 9.81` for the shallow water equations. -/
noncomputable def sweGravity : ℝ := 981 / 100
/-- Definitional unfolding of `sweGravity`. -/
theorem sweGravity_def : sweGravity = 981 / 100 := by rfl
/-- Benchmark mean fluid depth `H = 100` for the shallow water equations. -/
def sweMeanDepth : ℝ := 100
/-- Definitional unfolding of `sweMeanDepth`. -/
theorem sweMeanDepth_def : sweMeanDepth = 100 := by rfl
/-- Benchmark base Coriolis parameter `f₀ = 10⁻⁴` for the shallow water equations. -/
noncomputable def sweCoriolisF0 : ℝ := 1 / 10000
/-- Definitional unfolding of `sweCoriolisF0`. -/
theorem sweCoriolisF0_def : sweCoriolisF0 = 1 / 10000 := by rfl
/-- Benchmark meridional Coriolis gradient `β = 2 × 10⁻¹¹`. -/
noncomputable def sweCoriolisBeta : ℝ := 2 / 100000000000
/-- Definitional unfolding of `sweCoriolisBeta`. -/
theorem sweCoriolisBeta_def : sweCoriolisBeta = 2 / 100000000000 := by rfl
/-- Benchmark spatial domain half-width `L = 5 × 10⁵` for the shallow water equations. -/
def sweDomainHalfWidth : ℝ := 500000
/-- Definitional unfolding of `sweDomainHalfWidth`. -/
theorem sweDomainHalfWidth_def : sweDomainHalfWidth = 500000 := by rfl
/-- Benchmark Gaussian pulse width `σ = 5 × 10⁴` for the shallow water equations. -/
def sweSigma : ℝ := 50000
/-- Definitional unfolding of `sweSigma`. -/
theorem sweSigma_def : sweSigma = 50000 := by rfl

/-- Coriolis parameter `f(χ₂) = f₀ + β χ₂` under the `β`-plane approximation. -/
def coriolisBetaPlane (f₀ β χ₂ : ℝ) : ℝ := f₀ + β * χ₂
/-- Definitional unfolding of `coriolisBetaPlane`. -/
theorem coriolisBetaPlane_def (f₀ β : ℝ) :
    coriolisBetaPlane f₀ β = fun χ₂ ↦ f₀ + β * χ₂ := by rfl
/-- Pointwise evaluation of `coriolisBetaPlane`. -/
@[simp, grind =]
theorem coriolisBetaPlane_apply (f₀ β χ₂ : ℝ) : coriolisBetaPlane f₀ β χ₂ = f₀ + β * χ₂ := by rfl

/-- Positivity, non-degeneracy, and equatorial Coriolis evaluation for the geophysical shallow
water benchmark parameters. -/
theorem sweBenchmarkParams_valid :
    0 < sweGravity ∧ 0 < sweMeanDepth ∧ 0 < sweSigma ∧ sweSigma ≠ 0 ∧
      0 < sweDomainHalfWidth ∧ 0 < sweCoriolisF0 ∧ 0 < sweCoriolisBeta ∧
      coriolisBetaPlane sweCoriolisF0 sweCoriolisBeta 0 = sweCoriolisF0 := by
  norm_num [sweGravity_def, sweMeanDepth_def, sweSigma_def, sweDomainHalfWidth_def,
    sweCoriolisF0_def, sweCoriolisBeta_def, coriolisBetaPlane_apply]

/-- Randomized Gaussian free-surface elevation initial condition
`η(χ₁, χ₂, 0) = exp(-((χ₁ - μ₁)² + (χ₂ - μ₂)²) / (2 σ²))`. -/
noncomputable def sweGaussianHeight (μ₁ μ₂ σ χ₁ χ₂ : ℝ) : ℝ :=
  Real.exp (-(((χ₁ - μ₁) ^ 2 + (χ₂ - μ₂) ^ 2) / (2 * σ ^ 2)))
/-- Definitional unfolding of `sweGaussianHeight`. -/
theorem sweGaussianHeight_def (μ₁ μ₂ σ : ℝ) : sweGaussianHeight μ₁ μ₂ σ =
    fun χ₁ χ₂ ↦ Real.exp (-(((χ₁ - μ₁) ^ 2 + (χ₂ - μ₂) ^ 2) / (2 * σ ^ 2))) := by rfl
/-- Pointwise evaluation of `sweGaussianHeight`. -/
@[simp, grind =]
theorem sweGaussianHeight_apply (μ₁ μ₂ σ χ₁ χ₂ : ℝ) : sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ =
    Real.exp (-(((χ₁ - μ₁) ^ 2 + (χ₂ - μ₂) ^ 2) / (2 * σ ^ 2))) := by rfl

/-- `sweGaussianHeight` attains its unit peak `1` at the Gaussian center `(μ₁, μ₂)`. -/
theorem sweGaussianHeight_self (μ₁ μ₂ σ : ℝ) : sweGaussianHeight μ₁ μ₂ σ μ₁ μ₂ = 1 := by simp

/-- Away from `(μ₁, μ₂)`, `sweGaussianHeight` is strictly less than `1` whenever `σ ≠ 0`. -/
theorem sweGaussianHeight_lt_one_of_ne {μ₁ μ₂ σ χ₁ χ₂ : ℝ} (hσ : σ ≠ 0)
    (hne : (χ₁, χ₂) ≠ (μ₁, μ₂)) : sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ < 1 := by
  rw [sweGaussianHeight_apply, Real.exp_lt_one_iff, neg_lt_zero]
  have hden : 0 < 2 * σ ^ 2 := by positivity
  have hnum : 0 < (χ₁ - μ₁) ^ 2 + (χ₂ - μ₂) ^ 2 := by
    by_contra hle; push Not at hle
    have h₁ : (χ₁ - μ₁) ^ 2 = 0 := by nlinarith [sq_nonneg (χ₁ - μ₁), sq_nonneg (χ₂ - μ₂)]
    have h₂ : (χ₂ - μ₂) ^ 2 = 0 := by nlinarith [sq_nonneg (χ₁ - μ₁), sq_nonneg (χ₂ - μ₂)]
    exact hne (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h₁))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)))
  exact div_pos hnum hden

/-- `sweGaussianHeight` is strictly positive, bounded above by `1`, and strictly less than `1`
off-center whenever `σ ≠ 0`, so total column depth `η + H` satisfies `η + H > H` and `η + H > 0`
for any `H > 0`. -/
theorem sweGaussianHeight_bounds (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (χ₁ χ₂ H : ℝ) (hH : 0 < H) :
    0 < sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ ∧ sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ ≤ 1 ∧
      ((χ₁, χ₂) ≠ (μ₁, μ₂) → sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ < 1) ∧
      H < sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ + H ∧ 0 < sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ + H := by
  have hpos : 0 < sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ := by
    rw [sweGaussianHeight_apply]; exact Real.exp_pos _
  have hle : sweGaussianHeight μ₁ μ₂ σ χ₁ χ₂ ≤ 1 := by
    rw [sweGaussianHeight_apply]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  exact ⟨hpos, hle, sweGaussianHeight_lt_one_of_ne hσ, by linarith, add_pos hpos hH⟩

/-- Second-order centered finite difference in the `χ₁`-direction on a periodic `N × N` grid. -/
noncomputable def centeredDiff1 {N : ℕ} (Δx : ℝ) (φ : ZMod N × ZMod N → ℝ)
    (p : ZMod N × ZMod N) : ℝ := (φ (p.1 + 1, p.2) - φ (p.1 - 1, p.2)) / (2 * Δx)
/-- Definitional unfolding of `centeredDiff1`. -/
theorem centeredDiff1_def {N : ℕ} (Δx : ℝ) (φ : ZMod N × ZMod N → ℝ) :
    centeredDiff1 Δx φ = fun p ↦ (φ (p.1 + 1, p.2) - φ (p.1 - 1, p.2)) / (2 * Δx) := by rfl
/-- Pointwise evaluation of `centeredDiff1`. -/
@[simp, grind =]
theorem centeredDiff1_apply {N : ℕ} (Δx : ℝ) (φ : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) :
    centeredDiff1 Δx φ p = (φ (p.1 + 1, p.2) - φ (p.1 - 1, p.2)) / (2 * Δx) := by rfl

/-- Second-order centered finite difference in the `χ₂`-direction on a periodic `N × N` grid. -/
noncomputable def centeredDiff2 {N : ℕ} (Δx : ℝ) (φ : ZMod N × ZMod N → ℝ)
    (p : ZMod N × ZMod N) : ℝ := (φ (p.1, p.2 + 1) - φ (p.1, p.2 - 1)) / (2 * Δx)
/-- Definitional unfolding of `centeredDiff2`. -/
theorem centeredDiff2_def {N : ℕ} (Δx : ℝ) (φ : ZMod N × ZMod N → ℝ) :
    centeredDiff2 Δx φ = fun p ↦ (φ (p.1, p.2 + 1) - φ (p.1, p.2 - 1)) / (2 * Δx) := by rfl
/-- Pointwise evaluation of `centeredDiff2`. -/
@[simp, grind =]
theorem centeredDiff2_apply {N : ℕ} (Δx : ℝ) (φ : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) :
    centeredDiff2 Δx φ p = (φ (p.1, p.2 + 1) - φ (p.1, p.2 - 1)) / (2 * Δx) := by rfl

/-- Total discrete free-surface mass `∑ p, η p` on a periodic `N × N` grid. -/
def sweDiscreteMass {N : ℕ} [NeZero N] (η : ZMod N × ZMod N → ℝ) : ℝ := ∑ p : ZMod N × ZMod N, η p
/-- Definitional unfolding of `sweDiscreteMass`. -/
theorem sweDiscreteMass_def {N : ℕ} [NeZero N] :
    sweDiscreteMass (N := N) = fun η ↦ ∑ p : ZMod N × ZMod N, η p := by rfl
/-- Evaluation of `sweDiscreteMass`. -/
@[simp, grind =]
theorem sweDiscreteMass_apply {N : ℕ} [NeZero N] (η : ZMod N × ZMod N → ℝ) :
    sweDiscreteMass η = ∑ p : ZMod N × ZMod N, η p := by rfl

/-- Total discrete linearized shallow-water energy `(1/2) ∑ p, (g η(p)² + H u(p)² + H v(p)²)`. -/
noncomputable def sweDiscreteEnergy {N : ℕ} [NeZero N] (g H : ℝ) (η u v : ZMod N × ZMod N → ℝ) :
    ℝ := (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, (g * (η p) ^ 2 + H * (u p) ^ 2 + H * (v p) ^ 2)
/-- Definitional unfolding of `sweDiscreteEnergy`. -/
theorem sweDiscreteEnergy_def {N : ℕ} [NeZero N] (g H : ℝ) :
    sweDiscreteEnergy (N := N) g H = fun η u v ↦
      (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, (g * (η p) ^ 2 + H * (u p) ^ 2 + H * (v p) ^ 2) := by
  rfl
/-- Evaluation of `sweDiscreteEnergy`. -/
@[simp, grind =]
theorem sweDiscreteEnergy_apply {N : ℕ} [NeZero N] (g H : ℝ) (η u v : ZMod N × ZMod N → ℝ) :
    sweDiscreteEnergy g H η u v =
      (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, (g * (η p) ^ 2 + H * (u p) ^ 2 + H * (v p) ^ 2) := by
  rfl

private theorem sum_shift_fst {N : ℕ} [NeZero N] (f g : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, f p * g (p.1 + 1, p.2) =
      ∑ p : ZMod N × ZMod N, f (p.1 - 1, p.2) * g p := by
  refine (Fintype.sum_equiv ((Equiv.subRight (1 : ZMod N)).prodCongr (Equiv.refl _))
    (fun p ↦ f (p.1 - 1, p.2) * g p) (fun q ↦ f q * g (q.1 + 1, q.2)) ?_).symm
  intro p; simp [Prod.map, Equiv.subRight_apply, sub_add_cancel]

private theorem sum_shift_snd {N : ℕ} [NeZero N] (f g : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, f p * g (p.1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, f (p.1, p.2 - 1) * g p := by
  refine (Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subRight (1 : ZMod N)))
    (fun p ↦ f (p.1, p.2 - 1) * g p) (fun q ↦ f q * g (q.1, q.2 + 1)) ?_).symm
  intro p; simp [Prod.map, Equiv.subRight_apply, sub_add_cancel]

/-- Discrete summation-by-parts skew-adjointness of `centeredDiff1` on `ZMod N × ZMod N`. -/
theorem centeredDiff1_skew {N : ℕ} [NeZero N] (Δx : ℝ) (φ ψ : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, φ p * centeredDiff1 Δx ψ p =
      - ∑ p : ZMod N × ZMod N, centeredDiff1 Δx φ p * ψ p := by
  have h1 := sum_shift_fst φ ψ
  have h2 : ∑ p : ZMod N × ZMod N, φ p * ψ (p.1 - 1, p.2) =
      ∑ p : ZMod N × ZMod N, φ (p.1 + 1, p.2) * ψ p := by
    simpa only [mul_comm] using (sum_shift_fst ψ φ).symm
  have hnum : ∑ p : ZMod N × ZMod N, φ p * (ψ (p.1 + 1, p.2) - ψ (p.1 - 1, p.2)) =
      - ∑ p : ZMod N × ZMod N, (φ (p.1 + 1, p.2) - φ (p.1 - 1, p.2)) * ψ p := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2]; ring
  simp only [centeredDiff1_apply, mul_div_assoc', div_mul_eq_mul_div, ← Finset.sum_div, hnum,
    neg_div]

/-- Discrete summation-by-parts skew-adjointness of `centeredDiff2` on `ZMod N × ZMod N`. -/
theorem centeredDiff2_skew {N : ℕ} [NeZero N] (Δx : ℝ) (φ ψ : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, φ p * centeredDiff2 Δx ψ p =
      - ∑ p : ZMod N × ZMod N, centeredDiff2 Δx φ p * ψ p := by
  have h1 := sum_shift_snd φ ψ
  have h2 : ∑ p : ZMod N × ZMod N, φ p * ψ (p.1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, φ (p.1, p.2 + 1) * ψ p := by
    simpa only [mul_comm] using (sum_shift_snd ψ φ).symm
  have hnum : ∑ p : ZMod N × ZMod N, φ p * (ψ (p.1, p.2 + 1) - ψ (p.1, p.2 - 1)) =
      - ∑ p : ZMod N × ZMod N, (φ (p.1, p.2 + 1) - φ (p.1, p.2 - 1)) * ψ p := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2]; ring
  simp only [centeredDiff2_apply, mul_div_assoc', div_mul_eq_mul_div, ← Finset.sum_div, hnum,
    neg_div]

/-- Exact discrete mass conservation `d/dt ∑ p, η(t, p) = 0` for the linearized semi-discrete
centered finite-difference shallow water equations on a periodic `ZMod N × ZMod N` grid. -/
theorem sweDiscrete_mass_conserved {N : ℕ} [NeZero N] (Δx H : ℝ)
    {η u v : ℝ → ZMod N × ZMod N → ℝ} {t₁ t₂ : ℝ}
    (hη : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ η r p)
      (-H * (centeredDiff1 Δx (u t) p + centeredDiff2 Δx (v t) p)) (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) : sweDiscreteMass (η t) = sweDiscreteMass (η t₁) := by
  refine eq_of_hasDerivWithinAt_zero_Icc (g := fun r ↦ sweDiscreteMass (η r)) (fun s hs ↦ ?_) ht
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) (fun p _ ↦ hη s hs p)
  have h1 : ∑ p : ZMod N × ZMod N, centeredDiff1 Δx (u s) p = 0 := by
    simpa only [one_mul, centeredDiff1_apply, sub_self, zero_div, zero_mul, Finset.sum_const_zero,
      neg_zero] using centeredDiff1_skew Δx (fun _ ↦ (1 : ℝ)) (u s)
  have h2 : ∑ p : ZMod N × ZMod N, centeredDiff2 Δx (v s) p = 0 := by
    simpa only [one_mul, centeredDiff2_apply, sub_self, zero_div, zero_mul, Finset.sum_const_zero,
      neg_zero] using centeredDiff2_skew Δx (fun _ ↦ (1 : ℝ)) (v s)
  convert hsum using 1
  · ext r; simp
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, mul_zero, add_zero]

/-- Exact discrete energy conservation `d/dt E(t) = 0` for the linearized semi-discrete rotating
shallow water equations on a periodic `ZMod N × ZMod N` grid with Coriolis forcing `f`. -/
theorem sweDiscrete_energy_conserved {N : ℕ} [NeZero N] (Δx g H : ℝ)
    (f : ZMod N × ZMod N → ℝ) {η u v : ℝ → ZMod N × ZMod N → ℝ} {t₁ t₂ : ℝ}
    (hη : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ η r p)
      (-H * (centeredDiff1 Δx (u t) p + centeredDiff2 Δx (v t) p)) (Set.Icc t₁ t₂) t)
    (hu : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ u r p)
      (f p * v t p - g * centeredDiff1 Δx (η t) p) (Set.Icc t₁ t₂) t)
    (hv : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ v r p)
      (-f p * u t p - g * centeredDiff2 Δx (η t) p) (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    sweDiscreteEnergy g H (η t) (u t) (v t) = sweDiscreteEnergy g H (η t₁) (u t₁) (v t₁) := by
  refine eq_of_hasDerivWithinAt_zero_Icc
    (g := fun r ↦ sweDiscreteEnergy g H (η r) (u r) (v r)) (fun s hs ↦ ?_) ht
  have hterm : ∀ p ∈ (Finset.univ : Finset (ZMod N × ZMod N)),
      HasDerivWithinAt (fun r ↦ g * (η r p) ^ 2 + H * (u r p) ^ 2 + H * (v r p) ^ 2)
        ((-2 * g * H) * (η s p * centeredDiff1 Δx (u s) p + centeredDiff1 Δx (η s) p * u s p) +
          (-2 * g * H) * (η s p * centeredDiff2 Δx (v s) p + centeredDiff2 Δx (η s) p * v s p))
        (Set.Icc t₁ t₂) s := fun p _ ↦ by
    convert (((hη s hs p).pow 2).const_mul g).add (((hu s hs p).pow 2).const_mul H) |>.add
      (((hv s hs p).pow 2).const_mul H) using 1
    ring
  have hsum := (HasDerivWithinAt.sum hterm).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  · ext r; simp
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, centeredDiff1_skew Δx (η s) (u s),
      centeredDiff2_skew Δx (η s) (v s), neg_add_cancel, mul_zero, add_zero]

/-- Exact discrete mass conservation `d/dt ∑ p, η(t, p) = 0` for the partially nonlinear
semi-discrete continuity equation `∂_t η + D_1((η + H) u) + D_2((η + H) v) = 0` on a periodic
`ZMod N × ZMod N` grid. -/
theorem sweNonlinear_mass_conserved {N : ℕ} [NeZero N] (Δx H : ℝ)
    {η u v : ℝ → ZMod N × ZMod N → ℝ} {t₁ t₂ : ℝ}
    (hη : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ η r p)
      (-(centeredDiff1 Δx (fun q ↦ (η t q + H) * u t q) p +
        centeredDiff2 Δx (fun q ↦ (η t q + H) * v t q) p)) (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) : sweDiscreteMass (η t) = sweDiscreteMass (η t₁) := by
  refine eq_of_hasDerivWithinAt_zero_Icc (g := fun r ↦ sweDiscreteMass (η r)) (fun s hs ↦ ?_) ht
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) (fun p _ ↦ hη s hs p)
  have h1 : ∑ p : ZMod N × ZMod N, centeredDiff1 Δx (fun q ↦ (η s q + H) * u s q) p = 0 := by
    simpa only [one_mul, centeredDiff1_apply, sub_self, zero_div, zero_mul, Finset.sum_const_zero,
      neg_zero] using centeredDiff1_skew Δx (fun _ ↦ (1 : ℝ)) (fun q ↦ (η s q + H) * u s q)
  have h2 : ∑ p : ZMod N × ZMod N, centeredDiff2 Δx (fun q ↦ (η s q + H) * v s q) p = 0 := by
    simpa only [one_mul, centeredDiff2_apply, sub_self, zero_div, zero_mul, Finset.sum_const_zero,
      neg_zero] using centeredDiff2_skew Δx (fun _ ↦ (1 : ℝ)) (fun q ↦ (η s q + H) * v s q)
  convert hsum using 1
  · ext r; simp
  · simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, h1, h2, add_zero, neg_zero]

/-- Second-order centered finite difference in `χ₁` on a bounded `Fin N × Fin N` Cartesian grid
with homogeneous Neumann (even-reflection) boundary conditions across the left/right walls. -/
noncomputable def centeredDiffNeumann1 {N : ℕ} (Δx : ℝ) (φ : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) : ℝ :=
  ((if h : p.1.1 + 1 < N then φ (⟨p.1.1 + 1, h⟩, p.2) else φ p) -
    (if 0 < p.1.1 then φ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2) else φ p)) /
      (2 * Δx)
/-- Definitional unfolding of `centeredDiffNeumann1`. -/
theorem centeredDiffNeumann1_def {N : ℕ} (Δx : ℝ) (φ : Fin N × Fin N → ℝ) :
    centeredDiffNeumann1 Δx φ = fun p ↦
      ((if h : p.1.1 + 1 < N then φ (⟨p.1.1 + 1, h⟩, p.2) else φ p) -
        (if 0 < p.1.1 then φ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2) else φ p)) /
          (2 * Δx) := by rfl
/-- Pointwise evaluation of `centeredDiffNeumann1`. -/
@[simp, grind =]
theorem centeredDiffNeumann1_apply {N : ℕ} (Δx : ℝ) (φ : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    centeredDiffNeumann1 Δx φ p =
      ((if h : p.1.1 + 1 < N then φ (⟨p.1.1 + 1, h⟩, p.2) else φ p) -
        (if 0 < p.1.1 then φ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2) else φ p)) /
          (2 * Δx) := by rfl

/-- Second-order centered finite difference in `χ₂` on a bounded `Fin N × Fin N` Cartesian grid
with homogeneous Neumann (even-reflection) boundary conditions across the bottom/top walls. -/
noncomputable def centeredDiffNeumann2 {N : ℕ} (Δx : ℝ) (φ : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) : ℝ :=
  ((if h : p.2.1 + 1 < N then φ (p.1, ⟨p.2.1 + 1, h⟩) else φ p) -
    (if 0 < p.2.1 then φ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩) else φ p)) /
      (2 * Δx)
/-- Definitional unfolding of `centeredDiffNeumann2`. -/
theorem centeredDiffNeumann2_def {N : ℕ} (Δx : ℝ) (φ : Fin N × Fin N → ℝ) :
    centeredDiffNeumann2 Δx φ = fun p ↦
      ((if h : p.2.1 + 1 < N then φ (p.1, ⟨p.2.1 + 1, h⟩) else φ p) -
        (if 0 < p.2.1 then φ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩) else φ p)) /
          (2 * Δx) := by rfl
/-- Pointwise evaluation of `centeredDiffNeumann2`. -/
@[simp, grind =]
theorem centeredDiffNeumann2_apply {N : ℕ} (Δx : ℝ) (φ : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    centeredDiffNeumann2 Δx φ p =
      ((if h : p.2.1 + 1 < N then φ (p.1, ⟨p.2.1 + 1, h⟩) else φ p) -
        (if 0 < p.2.1 then φ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩) else φ p)) /
          (2 * Δx) := by rfl

/-- Second-order centered finite difference in `χ₁` on a bounded `Fin N × Fin N` Cartesian grid
with impermeable reflective walls (odd reflection across the left/right walls, enforcing zero
normal wall velocity / normal mass flux). -/
noncomputable def centeredDiffReflect1 {N : ℕ} (Δx : ℝ) (ψ : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) : ℝ :=
  ((if h : p.1.1 + 1 < N then ψ (⟨p.1.1 + 1, h⟩, p.2) else -ψ p) -
    (if 0 < p.1.1 then ψ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2) else -ψ p)) /
      (2 * Δx)
/-- Definitional unfolding of `centeredDiffReflect1`. -/
theorem centeredDiffReflect1_def {N : ℕ} (Δx : ℝ) (ψ : Fin N × Fin N → ℝ) :
    centeredDiffReflect1 Δx ψ = fun p ↦
      ((if h : p.1.1 + 1 < N then ψ (⟨p.1.1 + 1, h⟩, p.2) else -ψ p) -
        (if 0 < p.1.1 then ψ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2) else -ψ p)) /
          (2 * Δx) := by rfl
/-- Pointwise evaluation of `centeredDiffReflect1`. -/
@[simp, grind =]
theorem centeredDiffReflect1_apply {N : ℕ} (Δx : ℝ) (ψ : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    centeredDiffReflect1 Δx ψ p =
      ((if h : p.1.1 + 1 < N then ψ (⟨p.1.1 + 1, h⟩, p.2) else -ψ p) -
        (if 0 < p.1.1 then ψ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2) else -ψ p)) /
          (2 * Δx) := by rfl

/-- Second-order centered finite difference in `χ₂` on a bounded `Fin N × Fin N` Cartesian grid
with impermeable reflective walls (odd reflection across the bottom/top walls, enforcing zero
normal wall velocity / normal mass flux). -/
noncomputable def centeredDiffReflect2 {N : ℕ} (Δx : ℝ) (ψ : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) : ℝ :=
  ((if h : p.2.1 + 1 < N then ψ (p.1, ⟨p.2.1 + 1, h⟩) else -ψ p) -
    (if 0 < p.2.1 then ψ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩) else -ψ p)) /
      (2 * Δx)
/-- Definitional unfolding of `centeredDiffReflect2`. -/
theorem centeredDiffReflect2_def {N : ℕ} (Δx : ℝ) (ψ : Fin N × Fin N → ℝ) :
    centeredDiffReflect2 Δx ψ = fun p ↦
      ((if h : p.2.1 + 1 < N then ψ (p.1, ⟨p.2.1 + 1, h⟩) else -ψ p) -
        (if 0 < p.2.1 then ψ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩) else -ψ p)) /
          (2 * Δx) := by rfl
/-- Pointwise evaluation of `centeredDiffReflect2`. -/
@[simp, grind =]
theorem centeredDiffReflect2_apply {N : ℕ} (Δx : ℝ) (ψ : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    centeredDiffReflect2 Δx ψ p =
      ((if h : p.2.1 + 1 < N then ψ (p.1, ⟨p.2.1 + 1, h⟩) else -ψ p) -
        (if 0 < p.2.1 then ψ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩) else -ψ p)) /
          (2 * Δx) := by rfl

/-- Total discrete free-surface mass `∑ p, η p` on a bounded `Fin N × Fin N` Cartesian grid. -/
def sweReflectiveMass {N : ℕ} (η : Fin N × Fin N → ℝ) : ℝ := ∑ p : Fin N × Fin N, η p
/-- Definitional unfolding of `sweReflectiveMass`. -/
theorem sweReflectiveMass_def {N : ℕ} :
    sweReflectiveMass (N := N) = fun η ↦ ∑ p : Fin N × Fin N, η p := by rfl
/-- Evaluation of `sweReflectiveMass`. -/
@[simp, grind =]
theorem sweReflectiveMass_apply {N : ℕ} (η : Fin N × Fin N → ℝ) :
    sweReflectiveMass η = ∑ p : Fin N × Fin N, η p := by rfl

/-- Total discrete linearized shallow-water energy `(1/2) ∑ p, (g η(p)² + H u(p)² + H v(p)²)` on
`Fin N × Fin N`. -/
noncomputable def sweReflectiveEnergy {N : ℕ} (g H : ℝ) (η u v : Fin N × Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : Fin N × Fin N, (g * (η p) ^ 2 + H * (u p) ^ 2 + H * (v p) ^ 2)
/-- Definitional unfolding of `sweReflectiveEnergy`. -/
theorem sweReflectiveEnergy_def {N : ℕ} (g H : ℝ) :
    sweReflectiveEnergy (N := N) g H = fun η u v ↦
      (1 / 2 : ℝ) * ∑ p : Fin N × Fin N, (g * (η p) ^ 2 + H * (u p) ^ 2 + H * (v p) ^ 2) := by
  rfl
/-- Evaluation of `sweReflectiveEnergy`. -/
@[simp, grind =]
theorem sweReflectiveEnergy_apply {N : ℕ} (g H : ℝ) (η u v : Fin N × Fin N → ℝ) :
    sweReflectiveEnergy g H η u v =
      (1 / 2 : ℝ) * ∑ p : Fin N × Fin N, (g * (η p) ^ 2 + H * (u p) ^ 2 + H * (v p) ^ 2) := by
  rfl

private theorem sum_reflect_neumann_1d : ∀ {N : ℕ} (a b : Fin N → ℝ),
    ∑ i : Fin N,
      (a i * ((if h : i.1 + 1 < N then b ⟨i.1 + 1, h⟩ else -b i) -
          (if 0 < i.1 then b ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.2⟩ else -b i)) +
        ((if h : i.1 + 1 < N then a ⟨i.1 + 1, h⟩ else a i) -
          (if 0 < i.1 then a ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.2⟩ else a i)) * b i) = 0
  | 0, _, _ => by simp
  | m + 1, a, b => by
      let P : Fin (m + 1) → ℝ := fun i ↦
        if h : i.1 + 1 < m + 1 then a i * b ⟨i.1 + 1, h⟩ + a ⟨i.1 + 1, h⟩ * b i else 0
      let M : Fin (m + 1) → ℝ := fun i ↦
        if 0 < i.1 then
          a i * b ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.2⟩ +
            a ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.2⟩ * b i
        else 0
      have hterm : ∀ i : Fin (m + 1),
          a i * ((if h : i.1 + 1 < m + 1 then b ⟨i.1 + 1, h⟩ else -b i) -
              (if 0 < i.1 then b ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.2⟩ else -b i)) +
            ((if h : i.1 + 1 < m + 1 then a ⟨i.1 + 1, h⟩ else a i) -
              (if 0 < i.1 then a ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.2⟩ else a i)) * b i =
            P i - M i := fun i ↦ by
        dsimp only [P, M]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [Fin.sum_univ_castSucc P, Fin.sum_univ_succ M]
      have hPlast : P (Fin.last m) = 0 := by simp [P]
      have hM0 : M 0 = 0 := by simp [M]
      have hPM : ∀ k : Fin m, P k.castSucc = M k.succ := fun k ↦ by
        have hk1 : k.castSucc.1 + 1 < m + 1 := Nat.succ_lt_succ k.2
        have hk2 : 0 < k.succ.1 := Nat.succ_pos k.1
        have hsucc : (⟨k.castSucc.1 + 1, hk1⟩ : Fin (m + 1)) = k.succ := by ext; rfl
        have hpred : (⟨k.succ.1 - 1, (Nat.sub_le k.succ.1 1).trans_lt k.succ.2⟩ : Fin (m + 1)) =
            k.castSucc := by ext; simp
        simp only [P, M, hk1, ↓reduceDIte, hk2, ↓reduceIte, hsucc, hpred]; ring
      rw [hPlast, hM0, add_zero, zero_add, Finset.sum_congr rfl fun k _ ↦ hPM k, sub_self]

/-- Summation-by-parts skew-adjointness between `centeredDiffReflect1` (zero normal velocity at
walls) and `centeredDiffNeumann1` (homogeneous Neumann at walls) on `Fin N × Fin N`. -/
theorem centeredDiffReflect1_skew {N : ℕ} (Δx : ℝ) (φ ψ : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin N, φ p * centeredDiffReflect1 Δx ψ p =
      - ∑ p : Fin N × Fin N, centeredDiffNeumann1 Δx φ p * ψ p := by
  have hnum : ∑ p : Fin N × Fin N,
      (φ p * ((if h : p.1.1 + 1 < N then ψ (⟨p.1.1 + 1, h⟩, p.2) else -ψ p) -
          (if 0 < p.1.1 then ψ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2)
            else -ψ p)) +
        ((if h : p.1.1 + 1 < N then φ (⟨p.1.1 + 1, h⟩, p.2) else φ p) -
          (if 0 < p.1.1 then φ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2)
            else φ p)) * ψ p) = 0 := by
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_eq_zero fun j _ ↦ sum_reflect_neumann_1d (fun i ↦ φ (i, j)) (fun i ↦ ψ (i, j))
  have hnum' : ∑ p : Fin N × Fin N,
      φ p * ((if h : p.1.1 + 1 < N then ψ (⟨p.1.1 + 1, h⟩, p.2) else -ψ p) -
        (if 0 < p.1.1 then ψ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2)
          else -ψ p)) =
      - ∑ p : Fin N × Fin N,
        ((if h : p.1.1 + 1 < N then φ (⟨p.1.1 + 1, h⟩, p.2) else φ p) -
          (if 0 < p.1.1 then φ (⟨p.1.1 - 1, (Nat.sub_le p.1.1 1).trans_lt p.1.2⟩, p.2)
            else φ p)) * ψ p := by
    rw [Finset.sum_add_distrib] at hnum; linarith
  simp only [centeredDiffReflect1_apply, centeredDiffNeumann1_apply, mul_div_assoc',
    div_mul_eq_mul_div, ← Finset.sum_div, hnum', neg_div]

/-- Summation-by-parts skew-adjointness between `centeredDiffReflect2` (zero normal velocity at
walls) and `centeredDiffNeumann2` (homogeneous Neumann at walls) on `Fin N × Fin N`. -/
theorem centeredDiffReflect2_skew {N : ℕ} (Δx : ℝ) (φ ψ : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin N, φ p * centeredDiffReflect2 Δx ψ p =
      - ∑ p : Fin N × Fin N, centeredDiffNeumann2 Δx φ p * ψ p := by
  have hnum : ∑ p : Fin N × Fin N,
      (φ p * ((if h : p.2.1 + 1 < N then ψ (p.1, ⟨p.2.1 + 1, h⟩) else -ψ p) -
          (if 0 < p.2.1 then ψ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩)
            else -ψ p)) +
        ((if h : p.2.1 + 1 < N then φ (p.1, ⟨p.2.1 + 1, h⟩) else φ p) -
          (if 0 < p.2.1 then φ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩)
            else φ p)) * ψ p) = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ ↦ sum_reflect_neumann_1d (fun j ↦ φ (i, j)) (fun j ↦ ψ (i, j))
  have hnum' : ∑ p : Fin N × Fin N,
      φ p * ((if h : p.2.1 + 1 < N then ψ (p.1, ⟨p.2.1 + 1, h⟩) else -ψ p) -
        (if 0 < p.2.1 then ψ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩)
          else -ψ p)) =
      - ∑ p : Fin N × Fin N,
        ((if h : p.2.1 + 1 < N then φ (p.1, ⟨p.2.1 + 1, h⟩) else φ p) -
          (if 0 < p.2.1 then φ (p.1, ⟨p.2.1 - 1, (Nat.sub_le p.2.1 1).trans_lt p.2.2⟩)
            else φ p)) * ψ p := by
    rw [Finset.sum_add_distrib] at hnum; linarith
  simp only [centeredDiffReflect2_apply, centeredDiffNeumann2_apply, mul_div_assoc',
    div_mul_eq_mul_div, ← Finset.sum_div, hnum', neg_div]

/-- Exact discrete mass conservation `d/dt ∑ p, η(t, p) = 0` for the partially nonlinear shallow
water continuity equation on `Fin N × Fin N` under reflective walls
(homogeneous Neumann on `η` and zero normal velocity on `(u, v)` at the four boundaries). -/
theorem sweReflective_nonlinear_mass_conserved {N : ℕ} (Δx H : ℝ)
    {η u v : ℝ → Fin N × Fin N → ℝ} {t₁ t₂ : ℝ}
    (hη : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ η r p)
      (-(centeredDiffReflect1 Δx (fun q ↦ (η t q + H) * u t q) p +
        centeredDiffReflect2 Δx (fun q ↦ (η t q + H) * v t q) p)) (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) : sweReflectiveMass (η t) = sweReflectiveMass (η t₁) := by
  refine eq_of_hasDerivWithinAt_zero_Icc (g := fun r ↦ sweReflectiveMass (η r)) (fun s hs ↦ ?_) ht
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) (fun p _ ↦ hη s hs p)
  have hN1 : centeredDiffNeumann1 Δx (fun _ : Fin N × Fin N ↦ (1 : ℝ)) = 0 := by
    ext p; rw [centeredDiffNeumann1_apply]; split_ifs <;> simp
  have hN2 : centeredDiffNeumann2 Δx (fun _ : Fin N × Fin N ↦ (1 : ℝ)) = 0 := by
    ext p; rw [centeredDiffNeumann2_apply]; split_ifs <;> simp
  have h1 : ∑ p : Fin N × Fin N, centeredDiffReflect1 Δx (fun q ↦ (η s q + H) * u s q) p = 0 := by
    have hs1 := centeredDiffReflect1_skew Δx (fun _ ↦ (1 : ℝ)) (fun q ↦ (η s q + H) * u s q)
    simpa only [one_mul, hN1, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] using hs1
  have h2 : ∑ p : Fin N × Fin N, centeredDiffReflect2 Δx (fun q ↦ (η s q + H) * v s q) p = 0 := by
    have hs2 := centeredDiffReflect2_skew Δx (fun _ ↦ (1 : ℝ)) (fun q ↦ (η s q + H) * v s q)
    simpa only [one_mul, hN2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] using hs2
  convert hsum using 1
  · ext r; simp
  · simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, h1, h2, add_zero, neg_zero]

/-- Exact discrete energy conservation `d/dt E(t) = 0` for the linearized rotating shallow water
equations on `Fin N × Fin N` with reflective walls and Coriolis forcing `f`. -/
theorem sweReflective_energy_conserved {N : ℕ} (Δx g H : ℝ)
    (f : Fin N × Fin N → ℝ) {η u v : ℝ → Fin N × Fin N → ℝ} {t₁ t₂ : ℝ}
    (hη : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ η r p)
      (-H * (centeredDiffReflect1 Δx (u t) p + centeredDiffReflect2 Δx (v t) p))
      (Set.Icc t₁ t₂) t)
    (hu : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ u r p)
      (f p * v t p - g * centeredDiffNeumann1 Δx (η t) p) (Set.Icc t₁ t₂) t)
    (hv : ∀ t ∈ Set.Icc t₁ t₂, ∀ p, HasDerivWithinAt (fun r ↦ v r p)
      (-f p * u t p - g * centeredDiffNeumann2 Δx (η t) p) (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    sweReflectiveEnergy g H (η t) (u t) (v t) = sweReflectiveEnergy g H (η t₁) (u t₁) (v t₁) := by
  refine eq_of_hasDerivWithinAt_zero_Icc
    (g := fun r ↦ sweReflectiveEnergy g H (η r) (u r) (v r)) (fun s hs ↦ ?_) ht
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
      HasDerivWithinAt (fun r ↦ g * (η r p) ^ 2 + H * (u r p) ^ 2 + H * (v r p) ^ 2)
        ((-2 * g * H) *
            (η s p * centeredDiffReflect1 Δx (u s) p + centeredDiffNeumann1 Δx (η s) p * u s p) +
          (-2 * g * H) *
            (η s p * centeredDiffReflect2 Δx (v s) p + centeredDiffNeumann2 Δx (η s) p * v s p))
        (Set.Icc t₁ t₂) s := fun p _ ↦ by
    convert (((hη s hs p).pow 2).const_mul g).add (((hu s hs p).pow 2).const_mul H) |>.add
      (((hv s hs p).pow 2).const_mul H) using 1
    ring
  have hsum := (HasDerivWithinAt.sum hterm).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  · ext r; simp
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, centeredDiffReflect1_skew Δx (η s) (u s),
      centeredDiffReflect2_skew Δx (η s) (v s), neg_add_cancel, mul_zero, add_zero]

/-- Non-degeneracy of `centeredDiff1` on `ZMod 4 × ZMod 4`: for the periodic harmonic wave
`φ(p) = sin((π / 2) p₁)`, the discrete derivative at `(0, 0)` equals `1 / Δx ≠ 0` when `Δx ≠ 0`. -/
theorem centeredDiff1_nondegenerate {Δx : ℝ} (hΔx : Δx ≠ 0) :
    let φ : ZMod 4 × ZMod 4 → ℝ := fun p ↦ Real.sin ((Real.pi / 2) * (p.1.val : ℝ))
    centeredDiff1 Δx φ (0, 0) = 1 / Δx ∧ centeredDiff1 Δx φ (0, 0) ≠ 0 := by
  intro φ
  have hval1 : ((0 : ZMod 4) + 1).val = 1 := rfl
  have hval3 : ((0 : ZMod 4) - 1).val = 3 := rfl
  have hsin1 : φ ((0 : ZMod 4) + 1, 0) = 1 := by dsimp only [φ]; rw [hval1]; simp
  have hsin3 : φ ((0 : ZMod 4) - 1, 0) = -1 := by
    dsimp only [φ]; rw [hval3]
    have harg : (Real.pi / 2) * ((3 : ℕ) : ℝ) = Real.pi / 2 + Real.pi := by norm_num; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
  have heq : centeredDiff1 Δx φ (0, 0) = 1 / Δx := by
    rw [centeredDiff1_apply, hsin1, hsin3]
    have htwo : (1 - -1 : ℝ) = 2 * 1 := by norm_num
    rw [htwo, mul_div_mul_left 1 Δx two_ne_zero]
  exact ⟨heq, heq ▸ one_div_ne_zero hΔx⟩

/-- Non-stationary periodic standing-wave witness on `ZMod 4 × ZMod 4` with `Δx = 1`, `g = 1`,
`H = 1`, and `f = 0`, jointly satisfying all semi-discrete ODE hypotheses of
`sweDiscrete_mass_conserved` and `sweDiscrete_energy_conserved` on `[0, π / 2]` with strictly
positive discrete energy. -/
theorem sweDiscrete_standingWave_witness :
    let φ : ZMod 4 × ZMod 4 → ℝ := fun p ↦ Real.sin ((Real.pi / 2) * (p.1.val : ℝ))
    let ψ : ZMod 4 × ZMod 4 → ℝ := fun p ↦ Real.cos ((Real.pi / 2) * (p.1.val : ℝ))
    let η : ℝ → ZMod 4 × ZMod 4 → ℝ := fun t p ↦ Real.cos t * φ p
    let u : ℝ → ZMod 4 × ZMod 4 → ℝ := fun t p ↦ -Real.sin t * ψ p
    let v : ℝ → ZMod 4 × ZMod 4 → ℝ := fun _ _ ↦ 0
    let f : ZMod 4 × ZMod 4 → ℝ := fun _ ↦ 0
    centeredDiff1 1 φ = ψ ∧ centeredDiff1 1 ψ = -φ ∧
      centeredDiff2 1 φ = 0 ∧ centeredDiff2 1 ψ = 0 ∧
      (∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ p, HasDerivWithinAt (fun r ↦ η r p)
        (-(1 : ℝ) * (centeredDiff1 1 (u t) p + centeredDiff2 1 (v t) p))
        (Set.Icc 0 (Real.pi / 2)) t) ∧
      (∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ p, HasDerivWithinAt (fun r ↦ u r p)
        (f p * v t p - (1 : ℝ) * centeredDiff1 1 (η t) p) (Set.Icc 0 (Real.pi / 2)) t) ∧
      (∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ p, HasDerivWithinAt (fun r ↦ v r p)
        (-f p * u t p - (1 : ℝ) * centeredDiff2 1 (η t) p) (Set.Icc 0 (Real.pi / 2)) t) ∧
      η 0 ≠ η (Real.pi / 2) ∧
      0 < sweDiscreteEnergy 1 1 (η 0) (u 0) (v 0) ∧
      sweDiscreteMass (η (Real.pi / 2)) = sweDiscreteMass (η 0) ∧
      sweDiscreteEnergy 1 1 (η (Real.pi / 2)) (u (Real.pi / 2)) (v (Real.pi / 2)) =
        sweDiscreteEnergy 1 1 (η 0) (u 0) (v 0) := by
  intro φ ψ η u v f
  have harg2 : (Real.pi / 2) * (2 : ℝ) = Real.pi := by ring
  have harg3 : (Real.pi / 2) * (3 : ℝ) = Real.pi / 2 + Real.pi := by ring
  have hφ0 : ∀ j, φ (0, j) = 0 := fun _ ↦ by change Real.sin ((Real.pi / 2) * (0 : ℕ)) = 0; simp
  have hφ1 : ∀ j, φ (1, j) = 1 := fun _ ↦ by change Real.sin ((Real.pi / 2) * (1 : ℕ)) = 1; simp
  have hφ2 : ∀ j, φ (2, j) = 0 := fun _ ↦ by
    change Real.sin ((Real.pi / 2) * ((2 : ℕ) : ℝ)) = 0; push_cast; rw [harg2, Real.sin_pi]
  have hφ3 : ∀ j, φ (3, j) = -1 := fun _ ↦ by
    change Real.sin ((Real.pi / 2) * ((3 : ℕ) : ℝ)) = -1
    push_cast; rw [harg3, Real.sin_add_pi, Real.sin_pi_div_two]
  have hψ0 : ∀ j, ψ (0, j) = 1 := fun _ ↦ by change Real.cos ((Real.pi / 2) * (0 : ℕ)) = 1; simp
  have hψ1 : ∀ j, ψ (1, j) = 0 := fun _ ↦ by change Real.cos ((Real.pi / 2) * (1 : ℕ)) = 0; simp
  have hψ2 : ∀ j, ψ (2, j) = -1 := fun _ ↦ by
    change Real.cos ((Real.pi / 2) * ((2 : ℕ) : ℝ)) = -1; push_cast; rw [harg2, Real.cos_pi]
  have hψ3 : ∀ j, ψ (3, j) = 0 := fun _ ↦ by
    change Real.cos ((Real.pi / 2) * ((3 : ℕ) : ℝ)) = 0
    push_cast; rw [harg3, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hd1φ : centeredDiff1 1 φ = ψ := by
    ext ⟨k, j⟩; rw [centeredDiff1_apply]; fin_cases k
    · change (φ (1, j) - φ (3, j)) / (2 * 1) = ψ (0, j); rw [hφ1, hφ3, hψ0]; norm_num
    · change (φ (2, j) - φ (0, j)) / (2 * 1) = ψ (1, j); rw [hφ2, hφ0, hψ1]; norm_num
    · change (φ (3, j) - φ (1, j)) / (2 * 1) = ψ (2, j); rw [hφ3, hφ1, hψ2]; norm_num
    · change (φ (0, j) - φ (2, j)) / (2 * 1) = ψ (3, j); rw [hφ0, hφ2, hψ3]; norm_num
  have hd1ψ : centeredDiff1 1 ψ = -φ := by
    ext ⟨k, j⟩; rw [centeredDiff1_apply, Pi.neg_apply]; fin_cases k
    · change (ψ (1, j) - ψ (3, j)) / (2 * 1) = -φ (0, j); rw [hψ1, hψ3, hφ0]; norm_num
    · change (ψ (2, j) - ψ (0, j)) / (2 * 1) = -φ (1, j); rw [hψ2, hψ0, hφ1]; norm_num
    · change (ψ (3, j) - ψ (1, j)) / (2 * 1) = -φ (2, j); rw [hψ3, hψ1, hφ2]; norm_num
    · change (ψ (0, j) - ψ (2, j)) / (2 * 1) = -φ (3, j); rw [hψ0, hψ2, hφ3]; norm_num
  have hd2φ : centeredDiff2 1 φ = 0 := by ext p; simp [centeredDiff2_apply, φ]
  have hd2ψ : centeredDiff2 1 ψ = 0 := by ext p; simp [centeredDiff2_apply, ψ]
  have hη_ode : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ p, HasDerivWithinAt (fun r ↦ η r p)
      (-(1 : ℝ) * (centeredDiff1 1 (u t) p + centeredDiff2 1 (v t) p))
      (Set.Icc 0 (Real.pi / 2)) t := fun t _ p ↦ by
    have hu_d1 : centeredDiff1 1 (u t) p = -Real.sin t * centeredDiff1 1 ψ p := by
      simp only [centeredDiff1_apply, u]; ring
    have hv_d2 : centeredDiff2 1 (v t) p = 0 := by simp [centeredDiff2_apply, v]
    have hderiv := ((Real.hasDerivAt_cos t).mul_const (φ p)).hasDerivWithinAt
      (s := Set.Icc 0 (Real.pi / 2))
    convert hderiv using 1
    rw [hu_d1, hv_d2, congrFun hd1ψ p, Pi.neg_apply]; ring
  have hu_ode : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ p, HasDerivWithinAt (fun r ↦ u r p)
      (f p * v t p - (1 : ℝ) * centeredDiff1 1 (η t) p) (Set.Icc 0 (Real.pi / 2)) t :=
    fun t _ p ↦ by
      have hη_d1 : centeredDiff1 1 (η t) p = Real.cos t * centeredDiff1 1 φ p := by
        simp only [centeredDiff1_apply, η]; ring
      have hderiv := (((Real.hasDerivAt_sin t).neg).mul_const (ψ p)).hasDerivWithinAt
        (s := Set.Icc 0 (Real.pi / 2))
      convert hderiv using 1
      rw [hη_d1, congrFun hd1φ p]; simp [f, v]
  have hv_ode : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ p, HasDerivWithinAt (fun r ↦ v r p)
      (-f p * u t p - (1 : ℝ) * centeredDiff2 1 (η t) p) (Set.Icc 0 (Real.pi / 2)) t :=
    fun t _ p ↦ by
      have hη_d2 : centeredDiff2 1 (η t) p = Real.cos t * centeredDiff2 1 φ p := by
        simp only [centeredDiff2_apply, η]; ring
      convert hasDerivWithinAt_const t (Set.Icc 0 (Real.pi / 2)) (0 : ℝ) using 1
      rw [hη_d2, congrFun hd2φ p, Pi.zero_apply]; simp [f]
  have hne : η 0 ≠ η (Real.pi / 2) := fun heq ↦ by
    have h := congrFun heq (1, 0)
    simp [η, hφ1 0] at h
  have hE_pos : 0 < sweDiscreteEnergy 1 1 (η 0) (u 0) (v 0) := by
    rw [sweDiscreteEnergy_apply]
    have hsum : 0 < ∑ p : ZMod 4 × ZMod 4,
        ((1 : ℝ) * (η 0 p) ^ 2 + (1 : ℝ) * (u 0 p) ^ 2 + (1 : ℝ) * (v 0 p) ^ 2) :=
      Finset.sum_pos' (fun p _ ↦ by positivity)
        ⟨(1, 0), Finset.mem_univ _, by simp [η, u, v, hφ1 0]⟩
    exact mul_pos (by norm_num) hsum
  have ht_mem : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  exact ⟨hd1φ, hd1ψ, hd2φ, hd2ψ, hη_ode, hu_ode, hv_ode, hne, hE_pos,
    sweDiscrete_mass_conserved 1 1 hη_ode ht_mem,
    sweDiscrete_energy_conserved 1 1 1 f hη_ode hu_ode hv_ode ht_mem⟩

end ShallowWaterEquations

/-! ### 3. Noisy-Observation Latent Inference and 4D-Var Data Assimilation -/

section DataAssimilation

/-- Observation-space reconstruction guarantee for latent-space noisy-observation inference: if
`y_obs = P x₁ + ε`, `‖d(e(x₁)) - x₁‖ ≤ ε_AE`, `P` is `L_P`-Lipschitz, and `ẑ` minimizes
`‖P(d(z)) - y_obs‖` up to tolerance `δ`, then `‖P(d(ẑ)) - P x₁‖ ≤ L_P ε_AE + 2 ‖ε‖ + δ`. -/
theorem latent_noisy_inference_obs_bound {X Y Z 𝒯 : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (dlt : DynamicalLatentTwin X Z 𝒯) (P : X → Y) (x₁ : X) (ε : Y) (z_hat : Z)
    {L_P ε_AE δ : ℝ} (hLP : 0 ≤ L_P) (hP_lip : ∀ u v : X, ‖P u - P v‖ ≤ L_P * ‖u - v‖)
    (hAE : ‖dlt.autoencoder x₁ - x₁‖ ≤ ε_AE)
    (hmin : ‖P (dlt.decode z_hat) - (P x₁ + ε)‖ ≤
      ‖P (dlt.decode (dlt.encode x₁)) - (P x₁ + ε)‖ + δ) :
    ‖P (dlt.decode z_hat) - P x₁‖ ≤ L_P * ε_AE + 2 * ‖ε‖ + δ := by
  have h1 : ‖P (dlt.decode (dlt.encode x₁)) - P x₁‖ ≤ L_P * ε_AE := by
    rw [← dlt.autoencoder_apply]
    exact (hP_lip (dlt.autoencoder x₁) x₁).trans (mul_le_mul_of_nonneg_left hAE hLP)
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (P (dlt.decode (dlt.encode x₁))) (P x₁) (P x₁ + ε)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (P (dlt.decode z_hat)) (P x₁ + ε) (P x₁)
  have heps1 : ‖P x₁ - (P x₁ + ε)‖ = ‖ε‖ := by rw [sub_add_cancel_left, norm_neg]
  have heps2 : ‖(P x₁ + ε) - P x₁‖ = ‖ε‖ := by rw [add_sub_cancel_left]
  linarith

/-- Strong-constraint 4D-Var quadratic cost functional balancing background precision `Γ⁻¹` and
observation precisions `Ω_i⁻¹` along flow evaluations `Φ(t_i, t₀, x₀)`. -/
noncomputable def fourDVarCost {n m k : ℕ} (x₀_b : EuclideanSpace ℝ (Fin n))
    (Γ_inv : Matrix (Fin n) (Fin n) ℝ) (Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (t_obs : Fin k → ℝ) (y_obs : Fin k → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (x₀ - x₀_b).ofLp (Γ_inv *ᵥ (x₀ - x₀_b).ofLp) +
    (1 / 2 : ℝ) * ∑ i : Fin k, dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
      (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp)
/-- Definitional unfolding of `fourDVarCost`. -/
theorem fourDVarCost_def {n m k : ℕ} (x₀_b : EuclideanSpace ℝ (Fin n))
    (Γ_inv : Matrix (Fin n) (Fin n) ℝ) (Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (t_obs : Fin k → ℝ) (y_obs : Fin k → EuclideanSpace ℝ (Fin m)) :
    fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs = fun x₀ ↦
      (1 / 2 : ℝ) * dotProduct (x₀ - x₀_b).ofLp (Γ_inv *ᵥ (x₀ - x₀_b).ofLp) +
        (1 / 2 : ℝ) * ∑ i : Fin k, dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
          (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp) := by rfl
/-- Pointwise evaluation of `fourDVarCost`. -/
@[simp, grind =]
theorem fourDVarCost_apply {n m k : ℕ} (x₀_b : EuclideanSpace ℝ (Fin n))
    (Γ_inv : Matrix (Fin n) (Fin n) ℝ) (Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (t_obs : Fin k → ℝ) (y_obs : Fin k → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀ =
      (1 / 2 : ℝ) * dotProduct (x₀ - x₀_b).ofLp (Γ_inv *ᵥ (x₀ - x₀_b).ofLp) +
        (1 / 2 : ℝ) * ∑ i : Fin k, dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
          (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp) := by rfl

/-- Gauss–Newton / linearized 4D-Var Hessian matrix `B = Γ⁻¹ + ∑_i (H_P M_i)ᵀ Ω_i⁻¹ (H_P M_i)`. -/
def fourDVarHessian {n m k : ℕ} (Γ_inv : Matrix (Fin n) (Fin n) ℝ)
    (Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ) (H_P : Matrix (Fin m) (Fin n) ℝ)
    (M_i : Fin k → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Γ_inv + ∑ i : Fin k, (H_P * M_i i)ᵀ * Ω_inv i * (H_P * M_i i)
/-- Definitional unfolding of `fourDVarHessian`. -/
theorem fourDVarHessian_def {n m k : ℕ} (Γ_inv : Matrix (Fin n) (Fin n) ℝ)
    (Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ) (H_P : Matrix (Fin m) (Fin n) ℝ)
    (M_i : Fin k → Matrix (Fin n) (Fin n) ℝ) : fourDVarHessian Γ_inv Ω_inv H_P M_i =
      Γ_inv + ∑ i : Fin k, (H_P * M_i i)ᵀ * Ω_inv i * (H_P * M_i i) := by rfl

/-- Nonnegativity of `fourDVarCost` whenever `Γ⁻¹` and all `Ω_i⁻¹` are positive semidefinite. -/
theorem fourDVarCost_nonneg {n m k : ℕ} (x₀_b : EuclideanSpace ℝ (Fin n))
    {Γ_inv : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ_inv.PosSemidef)
    {Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ} (hΩ : ∀ i, (Ω_inv i).PosSemidef)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (t_obs : Fin k → ℝ) (y_obs : Fin k → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀ := by
  have h1 : 0 ≤ dotProduct (x₀ - x₀_b).ofLp (Γ_inv *ᵥ (x₀ - x₀_b).ofLp) := by
    simpa using hΓ.dotProduct_mulVec_nonneg (x₀ - x₀_b).ofLp
  have h2 : 0 ≤ ∑ i : Fin k, dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
      (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp) :=
    Finset.sum_nonneg fun i _ ↦ by
      simpa using (hΩ i).dotProduct_mulVec_nonneg (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
  rw [fourDVarCost_apply]; positivity

private theorem continuous_quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ dotProduct v.ofLp (M *ᵥ v.ofLp)) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ dotProduct v.ofLp (M *ᵥ v.ofLp)) =
      fun v ↦ ∑ i : Fin d, EuclideanSpace.proj i v * ∑ j : Fin d, M i j * EuclideanSpace.proj j v :=
    funext fun v ↦ by simp [dotProduct, Matrix.mulVec]
  rw [heq]; fun_prop

/-- Existence of a global minimizer for the general nonlinear strong-constraint 4D-Var objective
on `EuclideanSpace ℝ (Fin n)` whenever `Γ⁻¹` is positive definite, each
`Ω_i⁻¹` is positive semidefinite, `P` is continuous, and `x₀ ↦ Φ(t_i, t₀, x₀)` is continuous for
every observation time `t_i`. -/
theorem fourDVar_exists_global_minimizer {n m k : ℕ} (x₀_b : EuclideanSpace ℝ (Fin n))
    {Γ_inv : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ_inv.PosDef)
    {Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ} (hΩ : ∀ i, (Ω_inv i).PosSemidef)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hP_cont : Continuous P)
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (t_obs : Fin k → ℝ)
    (hΦ_cont : ∀ i, Continuous (fun x₀ ↦ Φ (t_obs i) t₀ x₀))
    (y_obs : Fin k → EuclideanSpace ℝ (Fin m)) :
    ∃ x_hat : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x_hat ≤
        fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨x₀_b, fun x₀ ↦ ?_⟩
    have hsub : x₀ = x₀_b := by ext i; exact Fin.elim0 i
    rw [hsub]
  · let q : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ dotProduct v.ofLp (Γ_inv *ᵥ v.ofLp)
    have hq_cont : Continuous q := continuous_quadForm Γ_inv
    let J := fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs
    have hJ_cont : Continuous J := by
      have hbg : Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦ q (x₀ - x₀_b)) :=
        hq_cont.comp (continuous_id.sub continuous_const)
      have hterm : ∀ i : Fin k, Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
          dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
            (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp)) :=
        fun i ↦ (continuous_quadForm (Ω_inv i)).comp
          ((hP_cont.comp (hΦ_cont i)).sub continuous_const)
      have hobs : Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin k, dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
            (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp)) := by fun_prop
      have hJ_eq : J = fun x₀ ↦ (1 / 2 : ℝ) * q (x₀ - x₀_b) + (1 / 2 : ℝ) *
          ∑ i : Fin k, dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
            (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp) :=
        funext fun x₀ ↦ by dsimp only [J]; rw [fourDVarCost_apply]
      rw [hJ_eq]; fun_prop
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ), by simp [S]⟩
    obtain ⟨u_min, hu_mem, hu_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    have hu_norm : ‖u_min‖ = 1 := by simpa [S] using hu_mem
    have hu_ne : u_min.ofLp ≠ 0 := fun hz ↦ by
      have hu0 : u_min = 0 := by ext i; exact congrFun hz i
      rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
    let c : ℝ := q u_min
    have hc_pos : 0 < c := by simpa [c, q] using hΓ.dotProduct_mulVec_pos hu_ne
    have hq_coercive : ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ q v := fun v ↦ by
      by_cases hv : v = 0
      · simp [hv, q]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
        let u : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹ : ℝ) • v
        have hu_S : u ∈ S := by
          simp [S, u, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
        have hmin_u : c ≤ q u := hu_min hu_S
        have hqu : q u = (‖v‖⁻¹) ^ 2 * q v := by
          have hof : u.ofLp = ‖v‖⁻¹ • v.ofLp := rfl
          simp only [q, hof, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        rw [hqu] at hmin_u
        have hmul := mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖v‖)
        have hcancel : (‖v‖⁻¹) ^ 2 * q v * ‖v‖ ^ 2 = q v := by field_simp [hvn.ne']
        rwa [hcancel] at hmul
    have hJ_coercive : ∀ x₀ : EuclideanSpace ℝ (Fin n), (c / 2) * ‖x₀ - x₀_b‖ ^ 2 ≤ J x₀ :=
      fun x₀ ↦ by
        have hobs_nn : 0 ≤ ∑ i : Fin k, dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
            (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp) :=
          Finset.sum_nonneg fun i _ ↦ by
            simpa using (hΩ i).dotProduct_mulVec_nonneg (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
        have hbg_le := hq_coercive (x₀ - x₀_b)
        dsimp only [J]; rw [fourDVarCost_apply]; dsimp only [q] at hbg_le
        linarith
    have hJb_nn : 0 ≤ J x₀_b :=
      fourDVarCost_nonneg x₀_b hΓ.posSemidef hΩ P Φ t₀ t_obs y_obs x₀_b
    let R : ℝ := Real.sqrt (2 * J x₀_b / c) + 1
    have hR_nonneg : 0 ≤ R := by positivity
    obtain ⟨x_hat, hx_hat_mem, hx_hat_min⟩ :=
      (isCompact_closedBall x₀_b R).exists_isMinOn ⟨x₀_b, Metric.mem_closedBall_self hR_nonneg⟩
        hJ_cont.continuousOn
    have hhat_le_b : J x_hat ≤ J x₀_b := hx_hat_min (Metric.mem_closedBall_self hR_nonneg)
    refine ⟨x_hat, fun x₀ ↦ ?_⟩
    by_cases hx_mem : x₀ ∈ Metric.closedBall x₀_b R
    · exact hx_hat_min hx_mem
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_mem
      have hsqrt_lt : Real.sqrt (2 * J x₀_b / c) < ‖x₀ - x₀_b‖ :=
        lt_of_lt_of_le (by dsimp [R]; linarith) hx_mem.le
      have hsq_lt : 2 * J x₀_b / c < ‖x₀ - x₀_b‖ ^ 2 := by
        have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hsqrt_lt
        rwa [← sq, ← sq, Real.sq_sqrt (div_nonneg (by positivity) hc_pos.le)] at hsq
      have hJb_lt : J x₀_b < (c / 2) * ‖x₀ - x₀_b‖ ^ 2 := by
        have hm := mul_lt_mul_of_pos_left hsq_lt (half_pos hc_pos)
        have hcancel : c / 2 * (2 * J x₀_b / c) = J x₀_b := by field_simp [hc_pos.ne']
        rwa [hcancel] at hm
      exact hhat_le_b.trans (hJb_lt.le.trans (hJ_coercive x₀))

/-- Positive definiteness of `fourDVarHessian` whenever `Γ⁻¹` is positive definite and each
`Ω_i⁻¹` is positive semidefinite. -/
theorem fourDVarHessian_posDef {n m k : ℕ}
    {Γ_inv : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ_inv.PosDef)
    {Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ} (hΩ : ∀ i, (Ω_inv i).PosSemidef)
    (H_P : Matrix (Fin m) (Fin n) ℝ) (M_i : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    (fourDVarHessian Γ_inv Ω_inv H_P M_i).PosDef := by
  rw [fourDVarHessian_def]
  refine hΓ.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hΩ i).conjTranspose_mul_mul_same (H_P * M_i i)

/-- Exact second-order quadratic identity for `fourDVarCost` whenever the observation operator `P`
acts linearly via `H_P` and the flow `Φ(t_i, t₀, ·)` acts linearly via `M_i i` at each observation
time `t_i`. -/
theorem fourDVarCost_linear_quadratic_expansion {n m k : ℕ}
    (x₀_b : EuclideanSpace ℝ (Fin n)) (Γ_inv : Matrix (Fin n) (Fin n) ℝ)
    {Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ} (hΩ_symm : ∀ i, (Ω_inv i)ᵀ = Ω_inv i)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H_P : Matrix (Fin m) (Fin n) ℝ) (M_i : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (t₀ : ℝ) (t_obs : Fin k → ℝ) (y_obs : Fin k → EuclideanSpace ℝ (Fin m))
    (hP : ∀ x, P x = WithLp.toLp 2 (H_P *ᵥ x.ofLp))
    (hΦ : ∀ i x, Φ (t_obs i) t₀ x = WithLp.toLp 2 (M_i i *ᵥ x.ofLp))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let g : Fin n → ℝ := - ∑ i : Fin k, (H_P * M_i i)ᵀ *ᵥ
      (Ω_inv i *ᵥ ((y_obs i).ofLp - (H_P * M_i i) *ᵥ x₀_b.ofLp))
    let B := fourDVarHessian Γ_inv Ω_inv H_P M_i
    fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀ =
      fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀_b + dotProduct g (x₀ - x₀_b).ofLp +
        (1 / 2 : ℝ) * dotProduct (x₀ - x₀_b).ofLp (B *ᵥ (x₀ - x₀_b).ofLp) := by
  intro g B
  let δx : Fin n → ℝ := (x₀ - x₀_b).ofLp
  have hΦ_eval : ∀ (i : Fin k) (x : EuclideanSpace ℝ (Fin n)),
      P (Φ (t_obs i) t₀ x) = WithLp.toLp 2 ((H_P * M_i i) *ᵥ x.ofLp) := fun i x ↦ by
    rw [hΦ i x, hP]; ext r; simp [Matrix.mulVec_mulVec]
  have hx₀_eq : x₀.ofLp = x₀_b.ofLp + δx := by ext r; simp [δx]
  have hobs_term : ∀ i : Fin k,
      dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
        (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp) =
      dotProduct (P (Φ (t_obs i) t₀ x₀_b) - y_obs i).ofLp
        (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀_b) - y_obs i).ofLp) -
      2 * dotProduct δx ((H_P * M_i i)ᵀ *ᵥ
        (Ω_inv i *ᵥ ((y_obs i).ofLp - (H_P * M_i i) *ᵥ x₀_b.ofLp))) +
      dotProduct δx (((H_P * M_i i)ᵀ * Ω_inv i * (H_P * M_i i)) *ᵥ δx) := fun i ↦ by
    let A := H_P * M_i i
    let r_vec : Fin m → ℝ := (y_obs i).ofLp - A *ᵥ x₀_b.ofLp
    let w : Fin m → ℝ := A *ᵥ δx
    have hdiff0 : (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp = w - r_vec := by
      rw [hΦ_eval i x₀]; ext j; simp [A, r_vec, w, hx₀_eq, Matrix.mulVec_add]; ring
    have hdiffb : (P (Φ (t_obs i) t₀ x₀_b) - y_obs i).ofLp = -r_vec := by
      rw [hΦ_eval i x₀_b]; ext j; simp [A, r_vec]
    have hsymm_quad : dotProduct w (Ω_inv i *ᵥ r_vec) = dotProduct r_vec (Ω_inv i *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hΩ_symm i, dotProduct_comm]
    have hcross : dotProduct w (Ω_inv i *ᵥ r_vec) = dotProduct δx (Aᵀ *ᵥ (Ω_inv i *ᵥ r_vec)) := by
      simp only [w]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hquad : dotProduct w (Ω_inv i *ᵥ w) = dotProduct δx ((Aᵀ * Ω_inv i * A) *ᵥ δx) := by
      calc dotProduct w (Ω_inv i *ᵥ w) = dotProduct δx (Aᵀ *ᵥ (Ω_inv i *ᵥ w)) := by
            simp only [w]
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              dotProduct_comm]
        _ = dotProduct δx ((Aᵀ * Ω_inv i * A) *ᵥ δx) := by
            simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hexp : dotProduct (w - r_vec) (Ω_inv i *ᵥ (w - r_vec)) =
        dotProduct (-r_vec) (Ω_inv i *ᵥ (-r_vec)) -
          2 * dotProduct w (Ω_inv i *ᵥ r_vec) + dotProduct w (Ω_inv i *ᵥ w) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_neg, dotProduct_sub, sub_dotProduct,
        dotProduct_neg, neg_dotProduct, hsymm_quad]; ring
    rw [hdiff0, hdiffb, hexp, hcross, hquad]
  have hB_quad : dotProduct δx (B *ᵥ δx) = dotProduct δx (Γ_inv *ᵥ δx) +
      ∑ i : Fin k, dotProduct δx (((H_P * M_i i)ᵀ * Ω_inv i * (H_P * M_i i)) *ᵥ δx) := by
    simp only [B, fourDVarHessian_def, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add,
      dotProduct_sum]
  have hg_lin : dotProduct g δx = - ∑ i : Fin k, dotProduct δx ((H_P * M_i i)ᵀ *ᵥ
      (Ω_inv i *ᵥ ((y_obs i).ofLp - (H_P * M_i i) *ᵥ x₀_b.ofLp))) := by
    simp only [g, neg_dotProduct, sum_dotProduct]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ dotProduct_comm _ δx)
  have hsum_obs : ∑ i : Fin k,
      dotProduct (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp
        (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀) - y_obs i).ofLp) =
      (∑ i : Fin k, dotProduct (P (Φ (t_obs i) t₀ x₀_b) - y_obs i).ofLp
        (Ω_inv i *ᵥ (P (Φ (t_obs i) t₀ x₀_b) - y_obs i).ofLp)) -
      2 * (∑ i : Fin k, dotProduct δx ((H_P * M_i i)ᵀ *ᵥ
        (Ω_inv i *ᵥ ((y_obs i).ofLp - (H_P * M_i i) *ᵥ x₀_b.ofLp)))) +
      (∑ i : Fin k, dotProduct δx (((H_P * M_i i)ᵀ * Ω_inv i * (H_P * M_i i)) *ᵥ δx)) := by
    simp only [hobs_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [fourDVarCost_apply, fourDVarCost_apply]
  have hxb_self : (x₀_b - x₀_b).ofLp = 0 := by simp
  change (1 / 2 : ℝ) * dotProduct δx (Γ_inv *ᵥ δx) + _ = _ + dotProduct g δx +
    (1 / 2 : ℝ) * dotProduct δx (B *ᵥ δx)
  rw [hxb_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_add, hsum_obs, hg_lin, hB_quad]
  ring

/-- Existence and strict uniqueness of the global 4D-Var analysis minimizer whenever `Γ⁻¹` is
positive definite, each `Ω_i⁻¹` is positive semidefinite, `P` acts linearly via `H_P`, and
`Φ(t_i, t₀, ·)` acts linearly via `M_i i`. -/
theorem fourDVar_unique_global_minimizer {n m k : ℕ} (x₀_b : EuclideanSpace ℝ (Fin n))
    {Γ_inv : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ_inv.PosDef)
    {Ω_inv : Fin k → Matrix (Fin m) (Fin m) ℝ} (hΩ : ∀ i, (Ω_inv i).PosSemidef)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H_P : Matrix (Fin m) (Fin n) ℝ) (M_i : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (t₀ : ℝ) (t_obs : Fin k → ℝ) (y_obs : Fin k → EuclideanSpace ℝ (Fin m))
    (hP : ∀ x, P x = WithLp.toLp 2 (H_P *ᵥ x.ofLp))
    (hΦ : ∀ i x, Φ (t_obs i) t₀ x = WithLp.toLp 2 (M_i i *ᵥ x.ofLp)) :
    ∃ x_hat : EuclideanSpace ℝ (Fin n),
      (∀ x₀ : EuclideanSpace ℝ (Fin n),
        fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x_hat ≤
          fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin n), x₀ ≠ x_hat →
        fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x_hat <
          fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀) := by
  have hΩ_symm : ∀ i, (Ω_inv i)ᵀ = Ω_inv i := fun i ↦ by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (hΩ i).1
  let B := fourDVarHessian Γ_inv Ω_inv H_P M_i
  have hB : B.PosDef := fourDVarHessian_posDef hΓ hΩ H_P M_i
  have hB_symm : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.1
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.2 hB.det_pos.ne'
  let g : Fin n → ℝ := - ∑ i : Fin k, (H_P * M_i i)ᵀ *ᵥ
    (Ω_inv i *ᵥ ((y_obs i).ofLp - (H_P * M_i i) *ᵥ x₀_b.ofLp))
  let δ_hat : Fin n → ℝ := B⁻¹ *ᵥ (-g)
  let x_hat : EuclideanSpace ℝ (Fin n) := x₀_b + WithLp.toLp 2 δ_hat
  have hx_hat_sub : (x_hat - x₀_b).ofLp = δ_hat := by ext r; simp [x_hat]
  have hnormal : B *ᵥ δ_hat = -g := by
    simp only [δ_hat, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
  have hexp_all : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀ =
        fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x_hat +
          (1 / 2 : ℝ) * dotProduct (x₀ - x_hat).ofLp (B *ᵥ (x₀ - x_hat).ofLp) := fun x₀ ↦ by
    let h : Fin n → ℝ := (x₀ - x_hat).ofLp
    have hδ : (x₀ - x₀_b).ofLp = δ_hat + h := by ext r; simp [h, x_hat, δ_hat]; ring
    have h0 := fourDVarCost_linear_quadratic_expansion x₀_b Γ_inv hΩ_symm P Φ H_P M_i t₀ t_obs
      y_obs hP hΦ x₀
    have h1 := fourDVarCost_linear_quadratic_expansion x₀_b Γ_inv hΩ_symm P Φ H_P M_i t₀ t_obs
      y_obs hP hΦ x_hat
    have hsymm_Bh : dotProduct δ_hat (B *ᵥ h) = dotProduct h (B *ᵥ δ_hat) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hB_symm, dotProduct_comm]
    have hlin_zero : dotProduct g h + (1 / 2 : ℝ) * dotProduct δ_hat (B *ᵥ h) +
        (1 / 2 : ℝ) * dotProduct h (B *ᵥ δ_hat) = 0 := by
      rw [hsymm_Bh, hnormal, dotProduct_neg, dotProduct_comm g h]; ring
    have hsplit :
        dotProduct g (δ_hat + h) + (1 / 2 : ℝ) * dotProduct (δ_hat + h) (B *ᵥ (δ_hat + h)) =
          (dotProduct g δ_hat + (1 / 2 : ℝ) * dotProduct δ_hat (B *ᵥ δ_hat)) +
            (dotProduct g h + (1 / 2 : ℝ) * dotProduct δ_hat (B *ᵥ h) +
              (1 / 2 : ℝ) * dotProduct h (B *ᵥ δ_hat)) +
            (1 / 2 : ℝ) * dotProduct h (B *ᵥ h) := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
    change fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀ = _
    rw [h0, h1, hδ, hx_hat_sub,
      add_assoc (fourDVarCost x₀_b Γ_inv Ω_inv P Φ t₀ t_obs y_obs x₀_b), hsplit, hlin_zero]
    ring
  refine ⟨x_hat, fun x₀ ↦ ?_, fun x₀ hne ↦ ?_⟩
  · rw [hexp_all x₀]
    have hnn : 0 ≤ dotProduct (x₀ - x_hat).ofLp (B *ᵥ (x₀ - x_hat).ofLp) := by
      simpa using hB.posSemidef.dotProduct_mulVec_nonneg (x₀ - x_hat).ofLp
    linarith
  · rw [hexp_all x₀]
    have hne_vec : (x₀ - x_hat).ofLp ≠ 0 := fun hzero ↦
      hne (by ext r; simpa [sub_eq_zero] using congrFun hzero r)
    have hpos : 0 < dotProduct (x₀ - x_hat).ofLp (B *ᵥ (x₀ - x_hat).ofLp) := by
      simpa using hB.dotProduct_mulVec_pos hne_vec
    linarith

/-- Concrete 2D non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` instantiating
`fourDVar_unique_global_minimizer` on the continuous-time harmonic oscillator flow
`Φ = linearFlow (harmonicMatrix 1)` with positive definite precision `Γ_inv = 1`, nontrivial
first-coordinate observation matrix `H_P = Matrix.of ![![1, 0]]`, observation times
`t_obs = ![0, π / 2]`, and unique global minimizer strictly distinct from the background `0`. -/
theorem fourDVar_twoDim_witness :
    let x₀_b : EuclideanSpace ℝ (Fin 2) := 0
    let Γ_inv : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω_inv : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let H_P : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let t_obs : Fin 2 → ℝ := ![0, Real.pi / 2]
    let y_obs : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![2]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 (H_P *ᵥ x.ofLp)
    let Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      linearFlow (harmonicMatrix 1)
    Γ_inv.PosDef ∧ H_P ≠ 0 ∧ t_obs 0 ≠ t_obs 1 ∧
      ∃ x_hat : EuclideanSpace ℝ (Fin 2), x_hat ≠ x₀_b ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin 2),
          fourDVarCost x₀_b Γ_inv Ω_inv P Φ 0 t_obs y_obs x_hat ≤
            fourDVarCost x₀_b Γ_inv Ω_inv P Φ 0 t_obs y_obs x₀) ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ x_hat →
          fourDVarCost x₀_b Γ_inv Ω_inv P Φ 0 t_obs y_obs x_hat <
            fourDVarCost x₀_b Γ_inv Ω_inv P Φ 0 t_obs y_obs x₀) := by
  intro x₀_b Γ_inv Ω_inv H_P t_obs y_obs P Φ
  have hΓ : Γ_inv.PosDef := posDef_one_fin
  have hΩ : ∀ i : Fin 2, (Ω_inv i).PosSemidef := fun _ ↦ posDef_one_fin.posSemidef
  have hHP : H_P ≠ 0 := fun hzero ↦ by
    have h00 : H_P 0 0 = 0 := congrFun (congrFun hzero 0) 0
    norm_num [H_P] at h00
  have htobs_ne : t_obs 0 ≠ t_obs 1 := by
    have hpi : 0 < Real.pi / 2 := by positivity
    dsimp only [t_obs]; exact hpi.ne
  let M_i : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, Matrix.of ![![0, 1], ![-1, 0]]]
  obtain ⟨hmeas, _, hlocLip, hgrowth⟩ := harmonicField_wellposed 1 (Real.pi / 2)
  have hT : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, hT⟩
  have htpi : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨hT, le_rfl⟩
  have hΦ : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      Φ (t_obs i) 0 x = WithLp.toLp 2 (M_i i *ᵥ x.ofLp) := fun i x ↦ by
    fin_cases i
    · have hexact := (harmonic_physicsAware_exact 1 hT hmeas hlocLip hgrowth ht0 ht0 x 0 le_rfl).1
      have hcf := harmonic_closed_form one_ne_zero hT hmeas hlocLip hgrowth ht0 ht0 x
      dsimp only [Φ, t_obs, M_i]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [← hexact, hcf]
      ext j; fin_cases j <;> simp
    · have hexact := (harmonic_physicsAware_exact 1 hT hmeas hlocLip hgrowth ht0 htpi x 0 le_rfl).1
      have hcf := harmonic_closed_form one_ne_zero hT hmeas hlocLip hgrowth ht0 htpi x
      dsimp only [Φ, t_obs, M_i]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← hexact, hcf]
      ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨x_hat, hle, hlt⟩ :=
    fourDVar_unique_global_minimizer x₀_b hΓ hΩ P Φ H_P M_i 0 t_obs y_obs (fun _ ↦ rfl) hΦ
  have hx_ne : x_hat ≠ x₀_b := fun hhat_zero ↦ by
    let x_one : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hmin_le : fourDVarCost x₀_b Γ_inv Ω_inv P Φ 0 t_obs y_obs x₀_b ≤
        fourDVarCost x₀_b Γ_inv Ω_inv P Φ 0 t_obs y_obs x_one := hhat_zero ▸ hle x_one
    have hcost0 : fourDVarCost x₀_b Γ_inv Ω_inv P Φ 0 t_obs y_obs x₀_b = 4 := by
      rw [fourDVarCost_apply, Fin.sum_univ_two, hΦ 0 x₀_b, hΦ 1 x₀_b]
      simp [x₀_b, Γ_inv, Ω_inv, P, H_P, M_i, y_obs, dotProduct, Matrix.mulVec]; norm_num
    have hcost1 : fourDVarCost x₀_b Γ_inv Ω_inv P Φ 0 t_obs y_obs x_one = 2 := by
      rw [fourDVarCost_apply, Fin.sum_univ_two, hΦ 0 x_one, hΦ 1 x_one]
      simp [x₀_b, x_one, Γ_inv, Ω_inv, P, H_P, M_i, y_obs, dotProduct, Matrix.mulVec]; norm_num
    linarith
  exact ⟨hΓ, hHP, htobs_ne, x_hat, hx_ne, hle, hlt⟩

end DataAssimilation

end Papers.arxiv_2509_20615
