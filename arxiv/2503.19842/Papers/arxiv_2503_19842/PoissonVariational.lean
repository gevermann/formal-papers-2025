module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred M. Grundland, Javier de Lucas,
   Bartosz M. Zawora, "Stability analysis of the $(1+1)$-dimensional Nambu-Goto action gas
   models", arXiv:2503.19842 (v1), https://arxiv.org/abs/2503.19842. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Infinite-Dimensional Variational Calculus and Hydrodynamic Poisson Structures

Formalization of the variational calculus, infinite-dimensional Poisson bracket axioms,
Hamiltonian evolution, Casimir invariants, and the $(1+1)$-dimensional hydrodynamic Poisson
bracket from Section 2 and Section 4 of Grundland, de Lucas, and Zawora (`arXiv:2503.19842v1`).

## Main declarations

- **Local functionals and variational derivatives**: `localFunctional`, `jetFunctional1D`,
  `firstVariationAt`, `eulerLagrangeExpr1D`, `hasDerivAt_localFunctional`,
  `firstVariationAt_localFunctional`, `firstVariationAt_localFunctional_on`,
  `firstVariationAt_localFunctional_prod`, `firstVariationAt_localFunctional_prod_on`,
  `integral_eulerLagrangeExpr1D_mul_eq`, and `firstVariationAt_jetFunctional1D_periodic`.
- **Infinite-dimensional Poisson structures and conservation laws**: `IsPoissonBracketOn`,
  `IsHamiltonianEvolutionOn`, `IsCasimirOn`, `IsHamiltonianCasimirOn`,
  `IsPoissonBracketOn.bracket_self`, `IsCasimirOn.isHamiltonianCasimirOn`,
  `IsHamiltonianEvolutionOn.hamiltonian_const`, `IsHamiltonianEvolutionOn.casimir_const`, and
  `IsHamiltonianEvolutionOn.extendedHamiltonian_const`.
- **$(1+1)$-dimensional hydrodynamic Poisson bracket**: `hydroBracketPairing`,
  `hydroBracketPairing_skew`, `IsPeriodicC1Coeff`, `affineHydroFunctional`,
  `hydroAffineSubmodule`, `hydroPoissonBracket`, `hydroPoissonBracket_affine`,
  `isPoissonBracketOn_hydroPoissonBracket`, `hydroPoissonBracket_trig_witness`, and
  `exists_nontrivial_hydroPoissonBracket`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.19842v1`):

- Section 2 (lines 249–261), local functionals and variational derivatives: `localFunctional`,
  `jetFunctional1D`, `firstVariationAt`, `eulerLagrangeExpr1D`,
  `firstVariationAt_localFunctional`, `firstVariationAt_localFunctional_prod`, and
  `firstVariationAt_jetFunctional1D_periodic`.
- Section 2 (lines 263–288), Poisson brackets without associative multiplication, Hamiltonian
  evolution eq. (2.3), and Casimir functionals eq. (2.4): `IsPoissonBracketOn`,
  `IsHamiltonianEvolutionOn`, `IsCasimirOn`, `IsHamiltonianCasimirOn`,
  `IsHamiltonianEvolutionOn.hamiltonian_const`, and `IsHamiltonianEvolutionOn.casimir_const`.
- Section 4.3 eq. (4.4) (line 442) and Section 5.3 (line 571), $(1+1)$-dimensional hydrodynamic
  Poisson bracket: `hydroBracketPairing`, `hydroBracketPairing_skew`, `hydroPoissonBracket`,
  `isPoissonBracketOn_hydroPoissonBracket`, and `hydroPoissonBracket_trig_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2503_19842

/-! ### 1. Local Functionals, Gateaux Variations, and 1D Euler–Lagrange Operators -/

section LocalFunctionals

/-- Zero-order local functional $F(u) = \int_\Omega f(u(x))\,d\mu(x)$ on `Ω → E`. -/
noncomputable def localFunctional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} (f : E → ℝ) (u : Ω → E) : ℝ :=
  ∫ x, f (u x) ∂μ

/-- Definitional unfolding of `localFunctional`. -/
theorem localFunctional_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} (f : E → ℝ) (u : Ω → E) :
    localFunctional μ f u = ∫ x, f (u x) ∂μ := rfl

/-- Integrating against the zero measure gives zero. -/
@[simp, grind =]
theorem localFunctional_zero_measure {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    (f : E → ℝ) (u : Ω → E) :
    localFunctional (0 : Measure Ω) f u = 0 := by simp [localFunctional_def]

/-- The local functional of the zero integrand vanishes. -/
@[simp, grind =]
theorem localFunctional_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} (u : Ω → E) :
    localFunctional μ (0 : E → ℝ) u = 0 := by simp [localFunctional_def]

/-- Scalar multiplication commutes unconditionally with `localFunctional`. -/
theorem localFunctional_const_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} (c : ℝ) (f : E → ℝ) (u : Ω → E) :
    localFunctional μ (fun z ↦ c * f z) u = c * localFunctional μ f u := by
  simpa [localFunctional_def] using integral_const_mul c (fun x ↦ f (u x))

/-- Additivity of `localFunctional` for integrable densities. -/
theorem localFunctional_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} {f g : E → ℝ} {u : Ω → E}
    (hf : Integrable (fun x ↦ f (u x)) μ) (hg : Integrable (fun x ↦ g (u x)) μ) :
    localFunctional μ (fun z ↦ f z + g z) u =
      localFunctional μ f u + localFunctional μ g u := by
  simpa [localFunctional_def] using integral_add hf hg

/-- Subtraction rule for `localFunctional` on integrable densities. -/
theorem localFunctional_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} {f g : E → ℝ} {u : Ω → E}
    (hf : Integrable (fun x ↦ f (u x)) μ) (hg : Integrable (fun x ↦ g (u x)) μ) :
    localFunctional μ (fun z ↦ f z - g z) u =
      localFunctional μ f u - localFunctional μ g u := by
  simpa [localFunctional_def] using integral_sub hf hg

/-- First-order 1D jet functional $F(u) = \int_a^b f(u(x), u'(x))\,dx$. -/
noncomputable def jetFunctional1D (a b : ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, f (u x, deriv u x)

/-- Definitional unfolding of `jetFunctional1D`. -/
theorem jetFunctional1D_def (a b : ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) :
    jetFunctional1D a b f u = ∫ x in a..b, f (u x, deriv u x) := rfl

/-- A 1D jet functional over a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =]
theorem jetFunctional1D_same (a : ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) :
    jetFunctional1D a a f u = 0 := intervalIntegral.integral_same

/-- A 1D jet functional with identically zero density vanishes. -/
theorem jetFunctional1D_zero (a b : ℝ) (u : ℝ → ℝ) :
    jetFunctional1D a b 0 u = 0 := intervalIntegral.integral_zero

/-- Reversing the integration endpoints negates `jetFunctional1D`. -/
theorem jetFunctional1D_symm (a b : ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) :
    jetFunctional1D b a f u = -jetFunctional1D a b f u := intervalIntegral.integral_symm a b

/-- Gateaux directional derivative $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
F(u + \varepsilon \Delta u)$. -/
noncomputable def firstVariationAt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → ℝ) (u Δu : V) : ℝ :=
  deriv (fun ε : ℝ ↦ F (u + ε • Δu)) 0

/-- Definitional unfolding of `firstVariationAt`. -/
theorem firstVariationAt_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → ℝ) (u Δu : V) :
    firstVariationAt F u Δu = deriv (fun ε : ℝ ↦ F (u + ε • Δu)) 0 := rfl

/-- The first variation in the zero direction vanishes unconditionally. -/
@[simp, grind =]
theorem firstVariationAt_zero_dir {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → ℝ) (u : V) :
    firstVariationAt F u 0 = 0 := by simp [firstVariationAt_def]

/-- The first variation of the zero functional vanishes unconditionally. -/
@[simp, grind =]
theorem firstVariationAt_zero_fun {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u Δu : V) :
    firstVariationAt (0 : V → ℝ) u Δu = 0 := by simp [firstVariationAt_def]

/-- The first variation of a constant functional vanishes unconditionally. -/
theorem firstVariationAt_const {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℝ) (u Δu : V) :
    firstVariationAt (fun _ ↦ c) u Δu = 0 := by simp [firstVariationAt_def]

/-- Computing `firstVariationAt` from a `HasDerivAt` along `ε ↦ u + ε • Δu`. -/
theorem firstVariationAt_of_hasDerivAt {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F : V → ℝ} {u Δu : V} {d : ℝ} (h : HasDerivAt (fun ε : ℝ ↦ F (u + ε • Δu)) d 0) :
    firstVariationAt F u Δu = d := h.deriv

/-- A Fréchet derivative at `u` computes `firstVariationAt F u Δu`. -/
theorem firstVariationAt_of_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {f' : V →L[ℝ] ℝ} {u : V} (hf : HasFDerivAt F f' u) (Δu : V) :
    firstVariationAt F u Δu = f' Δu := by
  have hline : HasDerivAt (fun ε : ℝ ↦ u + ε • Δu) Δu 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δu).const_add u
  have hf0 : HasFDerivAt F f' (u + (0 : ℝ) • Δu) := by simpa using hf
  exact (hf0.comp_hasDerivAt (0 : ℝ) hline).deriv

/-- Additivity of `firstVariationAt` for directionally differentiable functionals. -/
theorem firstVariationAt_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F G : V → ℝ} {u Δu : V}
    (hF : DifferentiableAt ℝ (fun ε : ℝ ↦ F (u + ε • Δu)) 0)
    (hG : DifferentiableAt ℝ (fun ε : ℝ ↦ G (u + ε • Δu)) 0) :
    firstVariationAt (F + G) u Δu = firstVariationAt F u Δu + firstVariationAt G u Δu := by
  rw [firstVariationAt_def, firstVariationAt_def, firstVariationAt_def]
  exact deriv_add hF hG

/-- Scalar homogeneity of `firstVariationAt` in the functional argument. -/
theorem firstVariationAt_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F : V → ℝ} {u Δu : V} (c : ℝ)
    (hF : DifferentiableAt ℝ (fun ε : ℝ ↦ F (u + ε • Δu)) 0) :
    firstVariationAt (c • F) u Δu = c * firstVariationAt F u Δu := by
  rw [firstVariationAt_def, firstVariationAt_def]
  exact deriv_const_mul c hF

/-- Pointwise 1D Euler–Lagrange variational derivative
$\frac{\delta F}{\delta u}(x) = \frac{\partial f}{\partial u}(u(x), u'(x))
- \frac{d}{dx}\left(\frac{\partial f}{\partial u_x}(u(x), u'(x))\right)$. -/
noncomputable def eulerLagrangeExpr1D (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun z ↦ f (z, deriv u x)) (u x) -
    deriv (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y)) x

/-- Definitional unfolding of `eulerLagrangeExpr1D`. -/
theorem eulerLagrangeExpr1D_def (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeExpr1D f u x =
      deriv (fun z ↦ f (z, deriv u x)) (u x) -
        deriv (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y)) x := rfl

/-- The Euler–Lagrange variational derivative of the zero density vanishes. -/
@[simp, grind =]
theorem eulerLagrangeExpr1D_zero (u : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeExpr1D 0 u x = 0 := by simp [eulerLagrangeExpr1D_def]

/-- The Euler–Lagrange variational derivative of a constant density vanishes. -/
theorem eulerLagrangeExpr1D_const (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeExpr1D (fun _ ↦ c) u x = 0 := by simp [eulerLagrangeExpr1D_def]

/-- For a velocity-independent density `(z, w) ↦ g z`, `eulerLagrangeExpr1D` reduces to
`deriv g (u x)`. -/
theorem eulerLagrangeExpr1D_fst (g : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeExpr1D (fun q ↦ g q.1) u x = deriv g (u x) := by simp [eulerLagrangeExpr1D_def]

end LocalFunctionals

/-! ### 2. Dominated-Convergence First Variations and Periodic Integration by Parts -/

section FirstVariationFormulas

/-- Open-domain first-variation differentiation under the integral sign for `localFunctional`
via dominated convergence. -/
theorem hasDerivAt_localFunctional_on {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} (hf : ∀ z ∈ S, HasFDerivAt f (df z) z)
    {u Δu : Ω → E} {bound : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ᵐ x ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) δ, u x + ε • Δu x ∈ S)
    (hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun x ↦ f (u x + ε • Δu x)) μ)
    (hdf_meas : AEStronglyMeasurable (fun x ↦ df (u x) (Δu x)) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖df (u x + ε • Δu x) (Δu x)‖ ≤ bound x)
    (hint : Integrable (fun x ↦ f (u x)) μ) (hbound_int : Integrable bound μ) :
    HasDerivAt (fun ε : ℝ ↦ localFunctional μ f (u + ε • Δu))
      (∫ x, df (u x) (Δu x) ∂μ) 0 := by
  have hint₀ : Integrable (fun x ↦ f (u x + (0 : ℝ) • Δu x)) μ := by simpa using hint
  have hdf₀ : AEStronglyMeasurable (fun x ↦ df (u x + (0 : ℝ) • Δu x) (Δu x)) μ := by
    simpa using hdf_meas
  have hdiff : ∀ᵐ x ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun s : ℝ ↦ f (u x + s • Δu x)) (df (u x + ε • Δu x) (Δu x)) ε := by
    filter_upwards [hmem] with x hx ε hε
    have hline : HasDerivAt (fun s : ℝ ↦ u x + s • Δu x) (Δu x) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (Δu x)).const_add (u x)
    exact (hf (u x + ε • Δu x) (hx ε hε)).comp_hasDerivAt ε hline
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    hF_meas hint₀ hdf₀ hbound hbound_int hdiff).2
  simpa [localFunctional_def] using hmain

/-- Open-domain first-variation formula for `localFunctional`. -/
theorem firstVariationAt_localFunctional_on {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} (hf : ∀ z ∈ S, HasFDerivAt f (df z) z)
    {u Δu : Ω → E} {bound : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ᵐ x ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) δ, u x + ε • Δu x ∈ S)
    (hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun x ↦ f (u x + ε • Δu x)) μ)
    (hdf_meas : AEStronglyMeasurable (fun x ↦ df (u x) (Δu x)) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖df (u x + ε • Δu x) (Δu x)‖ ≤ bound x)
    (hint : Integrable (fun x ↦ f (u x)) μ) (hbound_int : Integrable bound μ) :
    firstVariationAt (localFunctional μ f) u Δu = ∫ x, df (u x) (Δu x) ∂μ :=
  firstVariationAt_of_hasDerivAt
    (hasDerivAt_localFunctional_on μ hf hδ hmem hF_meas hdf_meas hbound hint hbound_int)

/-- First-variation `HasDerivAt` formula for `localFunctional` on a real normed space via
dominated convergence. -/
theorem hasDerivAt_localFunctional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {df : E → E →L[ℝ] ℝ} (hf : ∀ z, HasFDerivAt f (df z) z)
    {u Δu : Ω → E} (hu : AEStronglyMeasurable u μ) (hΔu : AEStronglyMeasurable Δu μ)
    (hdf_meas : AEStronglyMeasurable (fun x ↦ df (u x) (Δu x)) μ)
    {bound : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖df (u x + ε • Δu x) (Δu x)‖ ≤ bound x)
    (hint : Integrable (fun x ↦ f (u x)) μ) (hbound_int : Integrable bound μ) :
    HasDerivAt (fun ε : ℝ ↦ localFunctional μ f (u + ε • Δu))
      (∫ x, df (u x) (Δu x) ∂μ) 0 := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun x ↦ f (u x + ε • Δu x)) μ :=
    Eventually.of_forall fun ε ↦ hf_cont.comp_aestronglyMeasurable (hu.add (hΔu.const_smul ε))
  exact hasDerivAt_localFunctional_on μ (S := univ) (fun z _ ↦ hf z) hδ
    (Eventually.of_forall fun _ _ _ ↦ mem_univ _) hF_meas hdf_meas
    (Eventually.of_forall hbound) hint hbound_int

/-- First-variation formula for `localFunctional` on a real normed space. -/
theorem firstVariationAt_localFunctional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {df : E → E →L[ℝ] ℝ} (hf : ∀ z, HasFDerivAt f (df z) z)
    {u Δu : Ω → E} (hu : AEStronglyMeasurable u μ) (hΔu : AEStronglyMeasurable Δu μ)
    (hdf_meas : AEStronglyMeasurable (fun x ↦ df (u x) (Δu x)) μ)
    {bound : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖df (u x + ε • Δu x) (Δu x)‖ ≤ bound x)
    (hint : Integrable (fun x ↦ f (u x)) μ) (hbound_int : Integrable bound μ) :
    firstVariationAt (localFunctional μ f) u Δu = ∫ x, df (u x) (Δu x) ∂μ :=
  firstVariationAt_of_hasDerivAt
    (hasDerivAt_localFunctional μ hf hu hΔu hdf_meas hδ hbound hint hbound_int)

/-- Decomposition of a Fréchet derivative on `ℝ × ℝ` into coordinate partial derivatives. -/
theorem hasFDerivAt_prod_real_apply {f : ℝ → ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {p₀ ρ₀ : ℝ}
    (hf : HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1 q.2) L (p₀, ρ₀)) (δp δρ : ℝ) :
    L (δp, δρ) = deriv (fun s ↦ f s ρ₀) p₀ * δp + deriv (fun r ↦ f p₀ r) ρ₀ * δρ := by
  let g : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2
  have hg : HasFDerivAt g L (p₀, ρ₀) := hf
  have hp_line : HasDerivAt (fun s : ℝ ↦ (s, ρ₀)) (1, 0) p₀ := by
    simpa using (hasDerivAt_id p₀).prodMk (hasDerivAt_const p₀ ρ₀)
  have hρ_line : HasDerivAt (fun r : ℝ ↦ (p₀, r)) (0, 1) ρ₀ := by
    simpa using (hasDerivAt_const ρ₀ p₀).prodMk (hasDerivAt_id ρ₀)
  have hp_deriv : deriv (fun s ↦ f s ρ₀) p₀ = L (1, 0) := by
    simpa [g, Function.comp_def] using (hg.comp_hasDerivAt p₀ hp_line).deriv
  have hρ_deriv : deriv (fun r ↦ f p₀ r) ρ₀ = L (0, 1) := by
    simpa [g, Function.comp_def] using (hg.comp_hasDerivAt ρ₀ hρ_line).deriv
  have hvec : (δp, δρ) = δp • (1, 0) + δρ • (0, 1) := by ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp_deriv, hρ_deriv]
  ring

/-- Open-domain two-field first-variation formula for `localFunctional` on `E = ℝ × ℝ`. -/
theorem firstVariationAt_localFunctional_prod_on {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {f : ℝ → ℝ → ℝ} {df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ q ∈ S, HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1 q.2) (df q) q)
    {p ρ δp δρ : Ω → ℝ} (hp : AEStronglyMeasurable p μ) (hρ : AEStronglyMeasurable ρ μ)
    (hδp : AEStronglyMeasurable δp μ) (hδρ : AEStronglyMeasurable δρ μ)
    (hdf_meas : AEStronglyMeasurable (fun x ↦ df (p x, ρ x) (δp x, δρ x)) μ)
    {bound : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) δ, (p x + ε • δp x, ρ x + ε • δρ x) ∈ S)
    (hbound : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖df (p x + ε • δp x, ρ x + ε • δρ x) (δp x, δρ x)‖ ≤ bound x)
    (hint : Integrable (fun x ↦ f (p x) (ρ x)) μ) (hbound_int : Integrable bound μ) :
    firstVariationAt (localFunctional μ (fun q : ℝ × ℝ ↦ f q.1 q.2))
        (fun x ↦ (p x, ρ x)) (fun x ↦ (δp x, δρ x)) =
      ∫ x, (deriv (fun s ↦ f s (ρ x)) (p x) * δp x +
        deriv (fun r ↦ f (p x) r) (ρ x) * δρ x) ∂μ := by
  classical
  let g : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2
  have hg₀_cont : ContinuousOn g S := fun q hq ↦ (hf q hq).continuousAt.continuousWithinAt
  have hg₀_meas : Measurable (S.piecewise g 0) :=
    hg₀_cont.measurable_piecewise continuousOn_const hS.measurableSet
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ g ((fun y ↦ (p y, ρ y)) x + ε • (δp x, δρ x))) μ := by
    refine eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun ε hε ↦ ?_
    have hq_meas : AEStronglyMeasurable (fun x ↦ (p x + ε • δp x, ρ x + ε • δρ x)) μ :=
      (hp.add (hδp.const_smul ε)).prodMk (hρ.add (hδρ.const_smul ε))
    exact (hg₀_meas.comp_aemeasurable hq_meas.aemeasurable).aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ piecewise_eq_of_mem S g 0 (hmem x ε hε))
  rw [firstVariationAt_localFunctional_on μ hf hδ (Eventually.of_forall hmem) hF_meas hdf_meas
    (Eventually.of_forall hbound) hint hbound_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hx0 : (p x, ρ x) ∈ S := by simpa using hmem x 0 (Metric.mem_ball_self hδ)
  exact hasFDerivAt_prod_real_apply (hf (p x, ρ x) hx0) (δp x) (δρ x)

/-- Scalar two-field specialization (`E = ℝ × ℝ`) of the first-variation formula for
`localFunctional`. -/
theorem firstVariationAt_localFunctional_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : ℝ → ℝ → ℝ} {df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ q, HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1 q.2) (df q) q)
    {p ρ δp δρ : Ω → ℝ} (hp : AEStronglyMeasurable p μ) (hρ : AEStronglyMeasurable ρ μ)
    (hδp : AEStronglyMeasurable δp μ) (hδρ : AEStronglyMeasurable δρ μ)
    (hdf_meas : AEStronglyMeasurable (fun x ↦ df (p x, ρ x) (δp x, δρ x)) μ)
    {bound : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖df (p x + ε • δp x, ρ x + ε • δρ x) (δp x, δρ x)‖ ≤ bound x)
    (hint : Integrable (fun x ↦ f (p x) (ρ x)) μ) (hbound_int : Integrable bound μ) :
    firstVariationAt (localFunctional μ (fun q : ℝ × ℝ ↦ f q.1 q.2))
        (fun x ↦ (p x, ρ x)) (fun x ↦ (δp x, δρ x)) =
      ∫ x, (deriv (fun s ↦ f s (ρ x)) (p x) * δp x +
        deriv (fun r ↦ f (p x) r) (ρ x) * δρ x) ∂μ :=
  firstVariationAt_localFunctional_prod_on μ isOpen_univ (fun q _ ↦ hf q)
    hp hρ hδp hδρ hdf_meas hδ (fun _ _ _ ↦ mem_univ _) hbound hint hbound_int

/-- Periodic 1D Euler–Lagrange integration-by-parts identity on `[a, b]` using
`intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt`. -/
theorem integral_eulerLagrangeExpr1D_mul_eq {a b : ℝ} {f : ℝ × ℝ → ℝ} {u Δu : ℝ → ℝ}
    (hφv_cont : ContinuousOn (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y)) [[a, b]])
    (hΔu_cont : ContinuousOn Δu [[a, b]])
    (hφv_deriv : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y))
        (deriv (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y)) x) x)
    (hΔu_deriv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt Δu (deriv Δu x) x)
    (hφv'_int : IntervalIntegrable
      (deriv (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y))) volume a b)
    (hΔu'_int : IntervalIntegrable (deriv Δu) volume a b)
    (hφq_int : IntervalIntegrable
      (fun x ↦ deriv (fun z ↦ f (z, deriv u x)) (u x) * Δu x) volume a b)
    (hφv_per : deriv (fun w ↦ f (u b, w)) (deriv u b) =
      deriv (fun w ↦ f (u a, w)) (deriv u a))
    (hΔu_per : Δu b = Δu a) :
    ∫ x in a..b, (deriv (fun z ↦ f (z, deriv u x)) (u x) * Δu x +
        deriv (fun w ↦ f (u x, w)) (deriv u x) * deriv Δu x) =
      ∫ x in a..b, eulerLagrangeExpr1D f u x * Δu x := by
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hφv_cont hΔu_cont hφv_deriv hΔu_deriv hφv'_int hΔu'_int
  rw [hφv_per, hΔu_per, sub_self] at hibp
  have hint_prod : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y)) x * Δu x +
        deriv (fun w ↦ f (u x, w)) (deriv u x) * deriv Δu x) volume a b :=
    (hφv'_int.mul_continuousOn hΔu_cont).add (hΔu'_int.continuousOn_mul hφv_cont)
  have hint_first : IntervalIntegrable
      (fun x ↦ deriv (fun z ↦ f (z, deriv u x)) (u x) * Δu x +
        deriv (fun w ↦ f (u x, w)) (deriv u x) * deriv Δu x) volume a b :=
    hφq_int.add (hΔu'_int.continuousOn_mul hφv_cont)
  rw [← sub_zero (∫ x in a..b, _), ← hibp, ← intervalIntegral.integral_sub hint_first hint_prod]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [eulerLagrangeExpr1D_def]
  ring

/-- First-variation formula for a periodic `C²` 1D jet functional on `[a, b]` in terms of the
Euler–Lagrange variational derivative `eulerLagrangeExpr1D`. -/
theorem firstVariationAt_jetFunctional1D_periodic {a b : ℝ} {f : ℝ × ℝ → ℝ} {u Δu : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) (hΔu : ContDiff ℝ 1 Δu)
    (hu_per : u b = u a) (hdu_per : deriv u b = deriv u a) (hΔu_per : Δu b = Δu a) :
    firstVariationAt (jetFunctional1D a b f) u Δu =
      ∫ x in a..b, eulerLagrangeExpr1D f u x * Δu x := by
  let df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ f
  have hdf : ∀ q, HasFDerivAt f (df q) q := fun q ↦ (hf.differentiable two_ne_zero q).hasFDerivAt
  have hdf_cont : Continuous df := hf.continuous_fderiv two_ne_zero
  have hu_cont : Continuous u := hu.continuous
  have hdu_cont : Continuous (deriv u) := hu.continuous_deriv one_le_two
  have hΔu_cont : Continuous Δu := hΔu.continuous
  have hdΔu_cont : Continuous (deriv Δu) := hΔu.continuous_deriv le_rfl
  let F : ℝ → ℝ → ℝ := fun ε x ↦ f (u x + ε * Δu x, deriv u x + ε * deriv Δu x)
  let F' : ℝ → ℝ → ℝ :=
    fun ε x ↦ df (u x + ε * Δu x, deriv u x + ε * deriv Δu x) (Δu x, deriv Δu x)
  have harg : Continuous (fun p : ℝ × ℝ ↦
      (u p.2 + p.1 * Δu p.2, deriv u p.2 + p.1 * deriv Δu p.2)) :=
    (hu_cont.comp continuous_snd |>.add (continuous_fst.mul (hΔu_cont.comp continuous_snd))).prodMk
      (hdu_cont.comp continuous_snd |>.add (continuous_fst.mul (hdΔu_cont.comp continuous_snd)))
  have hF_cont : Continuous (Function.uncurry F) := hf.continuous.comp harg
  have hF'_cont : Continuous (Function.uncurry F') :=
    (hdf_cont.comp harg).clm_apply
      ((hΔu_cont.comp continuous_snd).prodMk (hdΔu_cont.comp continuous_snd))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_uIcc)
    |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hparam := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun ε ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x hx ε hε ↦
      hM (ε, x) ⟨Metric.ball_subset_closedBall hε, uIoc_subset_uIcc hx⟩)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun x _ ε _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ u x + s * Δu x) (Δu x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (Δu x)).const_add (u x)
      have h2 : HasDerivAt (fun s : ℝ ↦ deriv u x + s * deriv Δu x) (deriv Δu x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (deriv Δu x)).const_add (deriv u x)
      have hline : HasDerivAt (fun s : ℝ ↦ (u x + s * Δu x, deriv u x + s * deriv Δu x))
          (Δu x, deriv Δu x) ε := h1.prodMk h2
      change HasDerivAt (fun s ↦ f (u x + s * Δu x, deriv u x + s * deriv Δu x))
        (df (u x + ε * Δu x, deriv u x + ε * deriv Δu x) (Δu x, deriv Δu x)) ε
      exact (hdf (u x + ε * Δu x, deriv u x + ε * deriv Δu x)).comp_hasDerivAt ε hline)).2
  have hcongr : (fun ε : ℝ ↦ jetFunctional1D a b f (u + ε • Δu)) =
      fun ε : ℝ ↦ ∫ x in a..b, F ε x := by
    ext ε
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hd_add : deriv (u + ε • Δu) x = deriv u x + ε * deriv Δu x :=
      (((hu.differentiable two_ne_zero x).hasDerivAt).add
        (((hΔu.differentiable one_ne_zero x).hasDerivAt).const_mul ε)).deriv
    simp [F, hd_add]
  rw [firstVariationAt_def, hcongr, hparam.deriv]
  have hF'0 : (∫ x in a..b, F' 0 x) = ∫ x in a..b,
      (deriv (fun z ↦ f (z, deriv u x)) (u x) * Δu x +
        deriv (fun w ↦ f (u x, w)) (deriv u x) * deriv Δu x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simpa [F'] using hasFDerivAt_prod_real_apply (f := fun a b ↦ f (a, b))
      (hdf (u x, deriv u x)) (Δu x) (deriv Δu x)
  rw [hF'0]
  have hφv_c1 : ContDiff ℝ 1 (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y)) := by
    have hEq : (fun y ↦ deriv (fun w ↦ f (u y, w)) (deriv u y)) =
        fun y ↦ df (u y, deriv u y) (0, 1) := by
      ext y
      have hline : HasDerivAt (fun w : ℝ ↦ (u y, w)) (0, 1) (deriv u y) := by
        simpa using (hasDerivAt_const (deriv u y) (u y)).prodMk (hasDerivAt_id (deriv u y))
      exact ((hdf (u y, deriv u y)).comp_hasDerivAt (deriv u y) hline).deriv
    rw [hEq]
    have hdu_eq : deriv u = fun y ↦ fderiv ℝ u y 1 := by
      ext y
      exact (hu.differentiable two_ne_zero y).hasFDerivAt.hasDerivAt.deriv
    have hdu_c1 : ContDiff ℝ 1 (deriv u) := by
      rw [hdu_eq]
      exact (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    exact ((hf.fderiv_right (m := 1) le_rfl).comp ((hu.of_le one_le_two).prodMk hdu_c1))
      |>.clm_apply contDiff_const
  have hφq_cont : Continuous (fun x ↦ deriv (fun z ↦ f (z, deriv u x)) (u x)) := by
    have hEq : (fun x ↦ deriv (fun z ↦ f (z, deriv u x)) (u x)) =
        fun x ↦ df (u x, deriv u x) (1, 0) := by
      ext x
      have hline : HasDerivAt (fun z : ℝ ↦ (z, deriv u x)) (1, 0) (u x) := by
        simpa using (hasDerivAt_id (u x)).prodMk (hasDerivAt_const (u x) (deriv u x))
      exact ((hdf (u x, deriv u x)).comp_hasDerivAt (u x) hline).deriv
    rw [hEq]
    exact (hdf_cont.comp (hu_cont.prodMk hdu_cont)).clm_apply continuous_const
  exact integral_eulerLagrangeExpr1D_mul_eq hφv_c1.continuous.continuousOn
    hΔu_cont.continuousOn (fun x _ ↦ (hφv_c1.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hΔu.differentiable one_ne_zero x).hasDerivAt)
    ((hφv_c1.continuous_deriv le_rfl).intervalIntegrable a b)
    (hdΔu_cont.intervalIntegrable a b) ((hφq_cont.mul hΔu_cont).intervalIntegrable a b)
    (by rw [hu_per, hdu_per]) hΔu_per

end FirstVariationFormulas

/-! ### 3. Infinite-Dimensional Poisson Brackets, Hamiltonian Evolution, and Casimir Invariants -/

section PoissonStructures

/-- Infinite-dimensional Poisson bracket structure on `A : Submodule ℝ (V → ℝ)`: closure on `A`,
bilinearity on `A`, skew-symmetry on `A`, and the Jacobi identity on `A`. No associative
multiplication or Leibniz rule on `A` is assumed. -/
def IsPoissonBracketOn {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) : Prop :=
  (∀ F ∈ A, ∀ G ∈ A, br F G ∈ A) ∧
    (∀ (a : ℝ) (F₁ F₂ G : V → ℝ), F₁ ∈ A → F₂ ∈ A → G ∈ A →
      br (a • F₁ + F₂) G = a • br F₁ G + br F₂ G) ∧
    (∀ (a : ℝ) (F G₁ G₂ : V → ℝ), F ∈ A → G₁ ∈ A → G₂ ∈ A →
      br F (a • G₁ + G₂) = a • br F G₁ + br F G₂) ∧
    (∀ F ∈ A, ∀ G ∈ A, br F G = -br G F) ∧
    (∀ F ∈ A, ∀ G ∈ A, ∀ H ∈ A, br F (br G H) + br G (br H F) + br H (br F G) = 0)

/-- Definitional unfolding of `IsPoissonBracketOn`. -/
theorem isPoissonBracketOn_def {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) :
    IsPoissonBracketOn A br =
      ((∀ F ∈ A, ∀ G ∈ A, br F G ∈ A) ∧
        (∀ (a : ℝ) (F₁ F₂ G : V → ℝ), F₁ ∈ A → F₂ ∈ A → G ∈ A →
          br (a • F₁ + F₂) G = a • br F₁ G + br F₂ G) ∧
        (∀ (a : ℝ) (F G₁ G₂ : V → ℝ), F ∈ A → G₁ ∈ A → G₂ ∈ A →
          br F (a • G₁ + G₂) = a • br F G₁ + br F G₂) ∧
        (∀ F ∈ A, ∀ G ∈ A, br F G = -br G F) ∧
        (∀ F ∈ A, ∀ G ∈ A, ∀ H ∈ A, br F (br G H) + br G (br H F) + br H (br F G) = 0)) := rfl

/-- Characterization of `IsPoissonBracketOn`. -/
@[simp, grind =]
theorem isPoissonBracketOn_iff {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) :
    IsPoissonBracketOn A br ↔
      (∀ F ∈ A, ∀ G ∈ A, br F G ∈ A) ∧
        (∀ (a : ℝ) (F₁ F₂ G : V → ℝ), F₁ ∈ A → F₂ ∈ A → G ∈ A →
          br (a • F₁ + F₂) G = a • br F₁ G + br F₂ G) ∧
        (∀ (a : ℝ) (F G₁ G₂ : V → ℝ), F ∈ A → G₁ ∈ A → G₂ ∈ A →
          br F (a • G₁ + G₂) = a • br F G₁ + br F G₂) ∧
        (∀ F ∈ A, ∀ G ∈ A, br F G = -br G F) ∧
        (∀ F ∈ A, ∀ G ∈ A, ∀ H ∈ A, br F (br G H) + br G (br H F) + br H (br F G) = 0) :=
  Iff.rfl

/-- Constructor for `IsPoissonBracketOn` deriving right-linearity from left-linearity and
skew-symmetry. -/
theorem IsPoissonBracketOn.of_left_linear_skew_jacobi {V : Type*}
    {A : Submodule ℝ (V → ℝ)} {br : (V → ℝ) → (V → ℝ) → (V → ℝ)}
    (hclosed : ∀ F ∈ A, ∀ G ∈ A, br F G ∈ A)
    (hleft : ∀ (a : ℝ) (F₁ F₂ G : V → ℝ), F₁ ∈ A → F₂ ∈ A → G ∈ A →
      br (a • F₁ + F₂) G = a • br F₁ G + br F₂ G)
    (hskew : ∀ F ∈ A, ∀ G ∈ A, br F G = -br G F)
    (hjacobi : ∀ F ∈ A, ∀ G ∈ A, ∀ H ∈ A,
      br F (br G H) + br G (br H F) + br H (br F G) = 0) :
    IsPoissonBracketOn A br := by
  refine ⟨hclosed, hleft, ?_, hskew, hjacobi⟩
  intro a F G₁ G₂ hF hG₁ hG₂
  have hsum : a • G₁ + G₂ ∈ A := A.add_mem (A.smul_mem a hG₁) hG₂
  rw [hskew F hF (a • G₁ + G₂) hsum, hleft a G₁ G₂ F hG₁ hG₂ hF,
    hskew G₁ hG₁ F hF, hskew G₂ hG₂ F hF]
  ext u
  simp [add_comm]

/-- Closure of `A` under a Poisson bracket. -/
theorem IsPoissonBracketOn.bracket_mem {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} (hbr : IsPoissonBracketOn A br)
    {F G : V → ℝ} (hF : F ∈ A) (hG : G ∈ A) : br F G ∈ A := hbr.1 F hF G hG

/-- Left linear-combination rule on `A`. -/
theorem IsPoissonBracketOn.smul_add_left {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} (hbr : IsPoissonBracketOn A br)
    (a : ℝ) {F₁ F₂ G : V → ℝ} (hF₁ : F₁ ∈ A) (hF₂ : F₂ ∈ A) (hG : G ∈ A) :
    br (a • F₁ + F₂) G = a • br F₁ G + br F₂ G := hbr.2.1 a F₁ F₂ G hF₁ hF₂ hG

/-- Right linear-combination rule on `A`. -/
theorem IsPoissonBracketOn.smul_add_right {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} (hbr : IsPoissonBracketOn A br)
    (a : ℝ) {F G₁ G₂ : V → ℝ} (hF : F ∈ A) (hG₁ : G₁ ∈ A) (hG₂ : G₂ ∈ A) :
    br F (a • G₁ + G₂) = a • br F G₁ + br F G₂ := hbr.2.2.1 a F G₁ G₂ hF hG₁ hG₂

/-- Skew-symmetry on `A`. -/
theorem IsPoissonBracketOn.skew {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} (hbr : IsPoissonBracketOn A br)
    {F G : V → ℝ} (hF : F ∈ A) (hG : G ∈ A) : br F G = -br G F := hbr.2.2.2.1 F hF G hG

/-- Jacobi identity on `A`. -/
theorem IsPoissonBracketOn.jacobi {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} (hbr : IsPoissonBracketOn A br)
    {F G H : V → ℝ} (hF : F ∈ A) (hG : G ∈ A) (hH : H ∈ A) :
    br F (br G H) + br G (br H F) + br H (br F G) = 0 := hbr.2.2.2.2 F hF G hG H hH

/-- Every functional in `A` Poisson-commutes with itself. -/
theorem IsPoissonBracketOn.bracket_self {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} (hbr : IsPoissonBracketOn A br)
    {F : V → ℝ} (hF : F ∈ A) : br F F = 0 := by
  have h := hbr.skew hF hF
  ext u
  have hu : br F F u = -br F F u := congr_fun h u
  rw [Pi.zero_apply]
  linarith

/-- Hamiltonian evolution along a curve `u : ℝ → V` over `I : Set ℝ`:
$\frac{d}{dt} F(u(t)) = \{F, H\}(u(t))$ for all $F \in A$ and $t \in I$. -/
def IsHamiltonianEvolutionOn {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (H : V → ℝ) (I : Set ℝ) (u : ℝ → V) : Prop :=
  ∀ F ∈ A, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ F (u s)) (br F H (u t)) I t

/-- Definitional unfolding of `IsHamiltonianEvolutionOn`. -/
theorem isHamiltonianEvolutionOn_def {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (H : V → ℝ) (I : Set ℝ) (u : ℝ → V) :
    IsHamiltonianEvolutionOn A br H I u =
      (∀ F ∈ A, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ F (u s)) (br F H (u t)) I t) := rfl

/-- Characterization of `IsHamiltonianEvolutionOn`. -/
@[simp, grind =]
theorem isHamiltonianEvolutionOn_iff {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (H : V → ℝ) (I : Set ℝ) (u : ℝ → V) :
    IsHamiltonianEvolutionOn A br H I u ↔
      ∀ F ∈ A, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ F (u s)) (br F H (u t)) I t := Iff.rfl

/-- Casimir functional on `A`: $C \in A$ and $\{C, F\} = 0$ for all $F \in A$. -/
def IsCasimirOn {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (C : V → ℝ) : Prop :=
  C ∈ A ∧ ∀ F ∈ A, br C F = 0

/-- Definitional unfolding of `IsCasimirOn`. -/
theorem isCasimirOn_def {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (C : V → ℝ) :
    IsCasimirOn A br C = (C ∈ A ∧ ∀ F ∈ A, br C F = 0) := rfl

/-- Characterization of `IsCasimirOn`. -/
@[simp, grind =]
theorem isCasimirOn_iff {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (C : V → ℝ) :
    IsCasimirOn A br C ↔ C ∈ A ∧ ∀ F ∈ A, br C F = 0 := Iff.rfl

/-- Casimir functional relative to a specific Hamiltonian $H \in A$: $\{C, H\} = 0$. -/
def IsHamiltonianCasimirOn {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (H C : V → ℝ) : Prop :=
  C ∈ A ∧ H ∈ A ∧ br C H = 0

/-- Definitional unfolding of `IsHamiltonianCasimirOn`. -/
theorem isHamiltonianCasimirOn_def {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (H C : V → ℝ) :
    IsHamiltonianCasimirOn A br H C = (C ∈ A ∧ H ∈ A ∧ br C H = 0) := rfl

/-- Characterization of `IsHamiltonianCasimirOn`. -/
@[simp, grind =]
theorem isHamiltonianCasimirOn_iff {V : Type*} (A : Submodule ℝ (V → ℝ))
    (br : (V → ℝ) → (V → ℝ) → (V → ℝ)) (H C : V → ℝ) :
    IsHamiltonianCasimirOn A br H C ↔ C ∈ A ∧ H ∈ A ∧ br C H = 0 := Iff.rfl

/-- Every global Casimir functional on `A` Poisson-commutes with any Hamiltonian $H \in A$. -/
theorem IsCasimirOn.isHamiltonianCasimirOn {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} {C H : V → ℝ}
    (hC : IsCasimirOn A br C) (hH : H ∈ A) : IsHamiltonianCasimirOn A br H C :=
  ⟨hC.1, hH, hC.2 H hH⟩

private theorem const_on_convex_of_hasDerivWithinAt_zero {I : Set ℝ} {g : ℝ → ℝ}
    (hI : Convex ℝ I) (hg : ∀ s ∈ I, HasDerivWithinAt g 0 I s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) : g t = g t₀ := by
  have hle := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
    (fun _ _ ↦ by simp) ht₀ ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Conservation of the Hamiltonian $H(u(t)) = H(u(t_0))$ along a Hamiltonian evolution on a
convex time set $I$. -/
theorem IsHamiltonianEvolutionOn.hamiltonian_const {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} {H : V → ℝ} {I : Set ℝ} {u : ℝ → V}
    (hI : Convex ℝ I) (hbr : IsPoissonBracketOn A br) (hH : H ∈ A)
    (hu : IsHamiltonianEvolutionOn A br H I u) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    H (u t) = H (u t₀) := by
  refine const_on_convex_of_hasDerivWithinAt_zero (g := fun s ↦ H (u s)) hI
    (fun s hs ↦ ?_) ht₀ ht
  simpa [hbr.bracket_self hH] using hu H hH s hs

/-- Conservation of a Casimir functional $C(u(t)) = C(u(t_0))$ along a Hamiltonian evolution on a
convex time set $I$. -/
theorem IsHamiltonianEvolutionOn.casimir_const {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} {H C : V → ℝ} {I : Set ℝ} {u : ℝ → V}
    (hI : Convex ℝ I) (hC : IsHamiltonianCasimirOn A br H C)
    (hu : IsHamiltonianEvolutionOn A br H I u) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    C (u t) = C (u t₀) := by
  refine const_on_convex_of_hasDerivWithinAt_zero (g := fun s ↦ C (u s)) hI
    (fun s hs ↦ ?_) ht₀ ht
  simpa [hC.2.2] using hu C hC.1 s hs

/-- Conservation of the extended Hamiltonian $(H + C)(u(t)) = (H + C)(u(t_0))$ along a
Hamiltonian evolution on a convex time set $I$. -/
theorem IsHamiltonianEvolutionOn.extendedHamiltonian_const {V : Type*} {A : Submodule ℝ (V → ℝ)}
    {br : (V → ℝ) → (V → ℝ) → (V → ℝ)} {H C : V → ℝ} {I : Set ℝ} {u : ℝ → V}
    (hI : Convex ℝ I) (hbr : IsPoissonBracketOn A br) (hC : IsHamiltonianCasimirOn A br H C)
    (hu : IsHamiltonianEvolutionOn A br H I u) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    (H + C) (u t) = (H + C) (u t₀) := by
  simp only [Pi.add_apply]
  rw [hu.hamiltonian_const hI hbr hC.2.1 ht₀ ht, hu.casimir_const hI hC ht₀ ht]

end PoissonStructures

/-! ### 4. Concrete $(1+1)$-Dimensional Hydrodynamic Poisson Bracket -/

section HydrodynamicBracket

/-- The $(1+1)$-dimensional hydrodynamic Poisson bracket pairing
$\{F, G\} = -\int_a^b \left(\frac{\delta F}{\delta \rho}\partial_x\frac{\delta G}{\delta p}
+ \frac{\delta F}{\delta p}\partial_x\frac{\delta G}{\delta \rho}\right)\,dx$. -/
noncomputable def hydroBracketPairing (a b : ℝ) (δF_p δF_ρ δG_p δG_ρ : ℝ → ℝ) : ℝ :=
  -∫ x in a..b, (δF_ρ x * deriv δG_p x + δF_p x * deriv δG_ρ x)

/-- Definitional unfolding of `hydroBracketPairing`. -/
theorem hydroBracketPairing_def (a b : ℝ) (δF_p δF_ρ δG_p δG_ρ : ℝ → ℝ) :
    hydroBracketPairing a b δF_p δF_ρ δG_p δG_ρ =
      -∫ x in a..b, (δF_ρ x * deriv δG_p x + δF_p x * deriv δG_ρ x) := rfl

/-- The hydrodynamic bracket pairing over a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =]
theorem hydroBracketPairing_same (a : ℝ) (δF_p δF_ρ δG_p δG_ρ : ℝ → ℝ) :
    hydroBracketPairing a a δF_p δF_ρ δG_p δG_ρ = 0 := by simp [hydroBracketPairing_def]

/-- The hydrodynamic bracket pairing vanishes when the first variational pair is zero. -/
@[simp, grind =]
theorem hydroBracketPairing_zero_left (a b : ℝ) (δG_p δG_ρ : ℝ → ℝ) :
    hydroBracketPairing a b 0 0 δG_p δG_ρ = 0 := by simp [hydroBracketPairing_def]

/-- The hydrodynamic bracket pairing vanishes when the second variational pair is zero. -/
@[simp, grind =]
theorem hydroBracketPairing_zero_right (a b : ℝ) (δF_p δF_ρ : ℝ → ℝ) :
    hydroBracketPairing a b δF_p δF_ρ 0 0 = 0 := by simp [hydroBracketPairing_def]

/-- Left linearity of `hydroBracketPairing`. -/
theorem hydroBracketPairing_smul_add_left {a b c : ℝ}
    {δF₁_p δF₁_ρ δF₂_p δF₂_ρ δG_p δG_ρ : ℝ → ℝ}
    (hint₁ : IntervalIntegrable
      (fun x ↦ δF₁_ρ x * deriv δG_p x + δF₁_p x * deriv δG_ρ x) volume a b)
    (hint₂ : IntervalIntegrable
      (fun x ↦ δF₂_ρ x * deriv δG_p x + δF₂_p x * deriv δG_ρ x) volume a b) :
    hydroBracketPairing a b (c • δF₁_p + δF₂_p) (c • δF₁_ρ + δF₂_ρ) δG_p δG_ρ =
      c * hydroBracketPairing a b δF₁_p δF₁_ρ δG_p δG_ρ +
        hydroBracketPairing a b δF₂_p δF₂_ρ δG_p δG_ρ := by
  simp only [hydroBracketPairing_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have heq : (fun x ↦ (c * δF₁_ρ x + δF₂_ρ x) * deriv δG_p x +
      (c * δF₁_p x + δF₂_p x) * deriv δG_ρ x) =
      fun x ↦ c * (δF₁_ρ x * deriv δG_p x + δF₁_p x * deriv δG_ρ x) +
        (δF₂_ρ x * deriv δG_p x + δF₂_p x * deriv δG_ρ x) := by ext x; ring
  rw [heq, intervalIntegral.integral_add (hint₁.const_mul c) hint₂,
    intervalIntegral.integral_const_mul]
  ring

/-- Skew-symmetry of `hydroBracketPairing` on `[a, b]` for periodic `C¹` variational derivatives. -/
theorem hydroBracketPairing_skew {a b : ℝ} {δF_p δF_ρ δG_p δG_ρ : ℝ → ℝ}
    (hFp : ContDiff ℝ 1 δF_p) (hFρ : ContDiff ℝ 1 δF_ρ)
    (hGp : ContDiff ℝ 1 δG_p) (hGρ : ContDiff ℝ 1 δG_ρ)
    (hFp_per : δF_p b = δF_p a) (hFρ_per : δF_ρ b = δF_ρ a)
    (hGp_per : δG_p b = δG_p a) (hGρ_per : δG_ρ b = δG_ρ a) :
    hydroBracketPairing a b δF_p δF_ρ δG_p δG_ρ =
      -hydroBracketPairing a b δG_p δG_ρ δF_p δF_ρ := by
  have h1 := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (a := a) (b := b)
    hFρ.continuous.continuousOn hGp.continuous.continuousOn
    (fun x _ ↦ (hFρ.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hGp.differentiable one_ne_zero x).hasDerivAt)
    ((hFρ.continuous_deriv le_rfl).intervalIntegrable a b)
    ((hGp.continuous_deriv le_rfl).intervalIntegrable a b)
  have h2 := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (a := a) (b := b)
    hFp.continuous.continuousOn hGρ.continuous.continuousOn
    (fun x _ ↦ (hFp.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hGρ.differentiable one_ne_zero x).hasDerivAt)
    ((hFp.continuous_deriv le_rfl).intervalIntegrable a b)
    ((hGρ.continuous_deriv le_rfl).intervalIntegrable a b)
  rw [hFρ_per, hGp_per, sub_self] at h1
  rw [hFp_per, hGρ_per, sub_self] at h2
  have hint_fg : IntervalIntegrable
      (fun x ↦ δF_ρ x * deriv δG_p x + δF_p x * deriv δG_ρ x) volume a b :=
    ((hFρ.continuous.mul (hGp.continuous_deriv le_rfl)).add
      (hFp.continuous.mul (hGρ.continuous_deriv le_rfl))).intervalIntegrable (μ := volume) a b
  have hint_gf : IntervalIntegrable
      (fun x ↦ δG_ρ x * deriv δF_p x + δG_p x * deriv δF_ρ x) volume a b :=
    ((hGρ.continuous.mul (hFp.continuous_deriv le_rfl)).add
      (hGp.continuous.mul (hFρ.continuous_deriv le_rfl))).intervalIntegrable (μ := volume) a b
  have hint1 : IntervalIntegrable
      (fun x ↦ deriv δF_ρ x * δG_p x + δF_ρ x * deriv δG_p x) volume a b :=
    (((hFρ.continuous_deriv le_rfl).mul hGp.continuous).add
      (hFρ.continuous.mul (hGp.continuous_deriv le_rfl))).intervalIntegrable (μ := volume) a b
  have hint2 : IntervalIntegrable
      (fun x ↦ deriv δF_p x * δG_ρ x + δF_p x * deriv δG_ρ x) volume a b :=
    (((hFp.continuous_deriv le_rfl).mul hGρ.continuous).add
      (hFp.continuous.mul (hGρ.continuous_deriv le_rfl))).intervalIntegrable (μ := volume) a b
  have hsum : (∫ x in a..b, (δF_ρ x * deriv δG_p x + δF_p x * deriv δG_ρ x)) +
      (∫ x in a..b, (δG_ρ x * deriv δF_p x + δG_p x * deriv δF_ρ x)) = 0 := by
    rw [← intervalIntegral.integral_add hint_fg hint_gf]
    have hrearr : (fun x ↦ (δF_ρ x * deriv δG_p x + δF_p x * deriv δG_ρ x) +
        (δG_ρ x * deriv δF_p x + δG_p x * deriv δF_ρ x)) =
        fun x ↦ (deriv δF_ρ x * δG_p x + δF_ρ x * deriv δG_p x) +
          (deriv δF_p x * δG_ρ x + δF_p x * deriv δG_ρ x) := by ext x; ring
    rw [hrearr, intervalIntegral.integral_add hint1 hint2, h1, h2, add_zero]
  simp only [hydroBracketPairing_def]
  linarith

/-- Predicate asserting that `α : ℝ → ℝ` is `C¹` and periodic on `[a, b]`. -/
def IsPeriodicC1Coeff (a b : ℝ) (α : ℝ → ℝ) : Prop := ContDiff ℝ 1 α ∧ α b = α a

/-- Definitional unfolding of `IsPeriodicC1Coeff`. -/
theorem isPeriodicC1Coeff_def (a b : ℝ) (α : ℝ → ℝ) :
    IsPeriodicC1Coeff a b α = (ContDiff ℝ 1 α ∧ α b = α a) := rfl

/-- Characterization of `IsPeriodicC1Coeff`. -/
@[simp, grind =]
theorem isPeriodicC1Coeff_iff (a b : ℝ) (α : ℝ → ℝ) :
    IsPeriodicC1Coeff a b α ↔ ContDiff ℝ 1 α ∧ α b = α a := Iff.rfl

/-- Affine hydrodynamic functional
$F(p, \rho) = c + \int_a^b (\alpha(x)\,p(x) + \beta(x)\,\rho(x))\,dx$
on continuous field pairs `(p, ρ) : C(ℝ, ℝ) × C(ℝ, ℝ)`. -/
noncomputable def affineHydroFunctional (a b c : ℝ) (α β : ℝ → ℝ)
    (u : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ :=
  c + ∫ x in a..b, (α x * u.1 x + β x * u.2 x)

/-- Definitional unfolding of `affineHydroFunctional`. -/
theorem affineHydroFunctional_def (a b c : ℝ) (α β : ℝ → ℝ) :
    affineHydroFunctional a b c α β =
      fun u : C(ℝ, ℝ) × C(ℝ, ℝ) ↦ c + ∫ x in a..b, (α x * u.1 x + β x * u.2 x) := rfl

/-- Evaluation of `affineHydroFunctional` on a continuous field pair `u`. -/
@[simp, grind =]
theorem affineHydroFunctional_apply (a b c : ℝ) (α β : ℝ → ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    affineHydroFunctional a b c α β u = c + ∫ x in a..b, (α x * u.1 x + β x * u.2 x) := rfl

/-- The Gateaux first variation of `affineHydroFunctional a b c α β` is the $L^2([a, b])$ pairing
with `(α, β)`. -/
theorem firstVariationAt_affineHydroFunctional {a b c : ℝ} {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) (u δu : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    firstVariationAt (affineHydroFunctional a b c α β) u δu =
      ∫ x in a..b, (α x * δu.1 x + β x * δu.2 x) := by
  have hint_u : IntervalIntegrable (fun x ↦ α x * u.1 x + β x * u.2 x) volume a b :=
    ((hα.mul u.1.continuous).add (hβ.mul u.2.continuous)).intervalIntegrable (μ := volume) a b
  have hint_δ : IntervalIntegrable (fun x ↦ α x * δu.1 x + β x * δu.2 x) volume a b :=
    ((hα.mul δu.1.continuous).add (hβ.mul δu.2.continuous)).intervalIntegrable (μ := volume) a b
  have hline : (fun ε : ℝ ↦ affineHydroFunctional a b c α β (u + ε • δu)) =
      fun ε : ℝ ↦ (c + ∫ x in a..b, (α x * u.1 x + β x * u.2 x)) +
        ε * ∫ x in a..b, (α x * δu.1 x + β x * δu.2 x) := by
    ext ε
    simp only [affineHydroFunctional_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hsplit : (fun x ↦ α x * (u.1 x + ε * δu.1 x) + β x * (u.2 x + ε * δu.2 x)) =
        fun x ↦ (α x * u.1 x + β x * u.2 x) + ε * (α x * δu.1 x + β x * δu.2 x) := by
      ext x; ring
    rw [hsplit, intervalIntegral.integral_add hint_u (hint_δ.const_mul ε),
      intervalIntegral.integral_const_mul]
    ring
  rw [firstVariationAt_def, hline]
  simp

private theorem affineHydroFunctional_add_eq {a b c₁ c₂ : ℝ} {α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hα₁ : Continuous α₁) (hβ₁ : Continuous β₁) (hα₂ : Continuous α₂) (hβ₂ : Continuous β₂) :
    affineHydroFunctional a b c₁ α₁ β₁ + affineHydroFunctional a b c₂ α₂ β₂ =
      affineHydroFunctional a b (c₁ + c₂) (α₁ + α₂) (β₁ + β₂) := by
  ext u
  have hint₁ : IntervalIntegrable (fun x ↦ α₁ x * u.1 x + β₁ x * u.2 x) volume a b :=
    ((hα₁.mul u.1.continuous).add (hβ₁.mul u.2.continuous)).intervalIntegrable (μ := volume) a b
  have hint₂ : IntervalIntegrable (fun x ↦ α₂ x * u.1 x + β₂ x * u.2 x) volume a b :=
    ((hα₂.mul u.1.continuous).add (hβ₂.mul u.2.continuous)).intervalIntegrable (μ := volume) a b
  have hadd := intervalIntegral.integral_add hint₁ hint₂
  have hpt : (fun x ↦ (α₁ x * u.1 x + β₁ x * u.2 x) + (α₂ x * u.1 x + β₂ x * u.2 x)) =
      fun x ↦ (α₁ + α₂) x * u.1 x + (β₁ + β₂) x * u.2 x := by
    ext x; simp only [Pi.add_apply]; ring
  rw [hpt] at hadd
  simp only [Pi.add_apply, affineHydroFunctional_apply] at hadd ⊢
  linarith

private theorem affineHydroFunctional_smul_eq {a b r c : ℝ} {α β : ℝ → ℝ} :
    r • affineHydroFunctional a b c α β =
      affineHydroFunctional a b (r * c) (r • α) (r • β) := by
  ext u
  have hmul := intervalIntegral.integral_const_mul (a := a) (b := b) (μ := volume) r
    (fun x ↦ α x * u.1 x + β x * u.2 x)
  have hpt : (fun x ↦ r * (α x * u.1 x + β x * u.2 x)) =
      fun x ↦ (r • α) x * u.1 x + (r • β) x * u.2 x := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hpt] at hmul
  simp only [Pi.smul_apply, smul_eq_mul, affineHydroFunctional_apply] at hmul ⊢
  linarith

/-- The linear subspace of periodic `C¹` affine hydrodynamic functionals on `[a, b]`. -/
noncomputable def hydroAffineSubmodule (a b : ℝ) :
    Submodule ℝ ((C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ) where
  carrier := {F | ∃ (c : ℝ) (α β : ℝ → ℝ), IsPeriodicC1Coeff a b α ∧ IsPeriodicC1Coeff a b β ∧
    F = affineHydroFunctional a b c α β}
  zero_mem' := ⟨0, 0, 0, ⟨contDiff_const, rfl⟩, ⟨contDiff_const, rfl⟩, by
    ext u; simp [affineHydroFunctional_apply]⟩
  add_mem' := by
    rintro F₁ F₂ ⟨c₁, α₁, β₁, hα₁, hβ₁, rfl⟩ ⟨c₂, α₂, β₂, hα₂, hβ₂, rfl⟩
    exact ⟨c₁ + c₂, α₁ + α₂, β₁ + β₂,
      ⟨hα₁.1.add hα₂.1, by simp [hα₁.2, hα₂.2]⟩,
      ⟨hβ₁.1.add hβ₂.1, by simp [hβ₁.2, hβ₂.2]⟩,
      affineHydroFunctional_add_eq hα₁.1.continuous hβ₁.1.continuous
        hα₂.1.continuous hβ₂.1.continuous⟩
  smul_mem' := by
    rintro r F ⟨c, α, β, hα, hβ, rfl⟩
    exact ⟨r * c, r • α, r • β, ⟨contDiff_const.mul hα.1, by simp [hα.2]⟩,
      ⟨contDiff_const.mul hβ.1, by simp [hβ.2]⟩, affineHydroFunctional_smul_eq⟩

/-- Membership characterization for `hydroAffineSubmodule`. -/
@[simp, grind =]
theorem mem_hydroAffineSubmodule_iff (a b : ℝ) (F : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ) :
    F ∈ hydroAffineSubmodule a b ↔
      ∃ (c : ℝ) (α β : ℝ → ℝ), IsPeriodicC1Coeff a b α ∧ IsPeriodicC1Coeff a b β ∧
        F = affineHydroFunctional a b c α β := Iff.rfl

private theorem eqOn_Ioo_of_integral_mul_eq {a b : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hint : (∫ x in a..b, γ₁ x * (γ₁ x - γ₂ x)) = ∫ x in a..b, γ₂ x * (γ₁ x - γ₂ x)) :
    EqOn γ₁ γ₂ (Ioo (min a b) (max a b)) := by
  have hsq : ∫ x in a..b, (γ₁ x - γ₂ x) ^ 2 = 0 := by
    have hint₁ : IntervalIntegrable (fun x ↦ γ₁ x * (γ₁ x - γ₂ x)) volume a b :=
      (hγ₁.mul (hγ₁.sub hγ₂)).intervalIntegrable (μ := volume) a b
    have hint₂ : IntervalIntegrable (fun x ↦ γ₂ x * (γ₁ x - γ₂ x)) volume a b :=
      (hγ₂.mul (hγ₁.sub hγ₂)).intervalIntegrable (μ := volume) a b
    have hsub := intervalIntegral.integral_sub hint₁ hint₂
    have hpt : (fun x ↦ γ₁ x * (γ₁ x - γ₂ x) - γ₂ x * (γ₁ x - γ₂ x)) =
        fun x ↦ (γ₁ x - γ₂ x) ^ 2 := by ext x; ring
    rw [hpt, hint, sub_self] at hsub
    exact hsub
  have hae : (fun x ↦ (γ₁ x - γ₂ x) ^ 2) =ᵐ[volume.restrict (Ioc a b ∪ Ioc b a)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((hγ₁.sub hγ₂).pow 2).intervalIntegrable a b)).mp hsq
  have hsub_set : Ioo (min a b) (max a b) ⊆ Ioc a b ∪ Ioc b a := by
    intro x hx
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab] at hx; exact Or.inl (Ioo_subset_Ioc_self hx)
    · rw [min_eq_right hba, max_eq_left hba] at hx; exact Or.inr (Ioo_subset_Ioc_self hx)
  have heq_oo := Measure.eqOn_Ioo_of_ae_eq volume
    (ae_restrict_of_ae_restrict_of_subset hsub_set hae)
    ((hγ₁.sub hγ₂).pow 2).continuousOn continuousOn_const
  intro x hx
  have h0 := heq_oo hx
  simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at h0
  exact h0

private theorem affineHydroFunctional_coeff_eqOn_Ioo {a b c₁ c₂ : ℝ} {α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hα₁ : Continuous α₁) (hβ₁ : Continuous β₁) (hα₂ : Continuous α₂) (hβ₂ : Continuous β₂)
    (heq : affineHydroFunctional a b c₁ α₁ β₁ = affineHydroFunctional a b c₂ α₂ β₂) :
    EqOn α₁ α₂ (Ioo (min a b) (max a b)) ∧ EqOn β₁ β₂ (Ioo (min a b) (max a b)) := by
  have hc : c₁ = c₂ := by simpa [affineHydroFunctional_apply] using congr_fun heq (0, 0)
  refine ⟨eqOn_Ioo_of_integral_mul_eq hα₁ hα₂ ?_, eqOn_Ioo_of_integral_mul_eq hβ₁ hβ₂ ?_⟩
  · simpa [affineHydroFunctional_apply, hc] using
      congr_fun heq (⟨fun x ↦ α₁ x - α₂ x, hα₁.sub hα₂⟩, 0)
  · simpa [affineHydroFunctional_apply, hc] using
      congr_fun heq (0, ⟨fun x ↦ β₁ x - β₂ x, hβ₁.sub hβ₂⟩)

private theorem hydroBracketPairing_congr_Ioo {a b : ℝ} {α₁ β₁ α₂ β₂ γ₁ δ₁ γ₂ δ₂ : ℝ → ℝ}
    (hα : EqOn α₁ α₂ (Ioo (min a b) (max a b))) (hβ : EqOn β₁ β₂ (Ioo (min a b) (max a b)))
    (hγ : EqOn γ₁ γ₂ (Ioo (min a b) (max a b))) (hδ : EqOn δ₁ δ₂ (Ioo (min a b) (max a b))) :
    hydroBracketPairing a b α₁ β₁ γ₁ δ₁ = hydroBracketPairing a b α₂ β₂ γ₂ δ₂ := by
  simp only [hydroBracketPairing_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(Ioo_ae_eq_Ioc : (Ioo (min a b) (max a b) : Set ℝ) =ᵐ[volume]
    Ioc (min a b) (max a b)).mem_iff] with x hx hxIoc
  have hxoo : x ∈ Ioo (min a b) (max a b) := hx.2 hxIoc
  have hnhds : Ioo (min a b) (max a b) ∈ 𝓝 x := isOpen_Ioo.mem_nhds hxoo
  rw [hβ hxoo, hα hxoo, (eventuallyEq_of_mem hnhds hγ).deriv_eq,
    (eventuallyEq_of_mem hnhds hδ).deriv_eq]

/-- Canonical choice of periodic `C¹` coefficient functions `(α, β)` representing an element
of `hydroAffineSubmodule a b` (defaulting to `(0, 0)` outside `hydroAffineSubmodule a b`). -/
noncomputable def extractHydroCoeff (a b : ℝ)
    (F : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) := by
  classical
  exact if hF : F ∈ hydroAffineSubmodule a b then
    let hEx := (mem_hydroAffineSubmodule_iff a b F).mp hF
    (hEx.choose_spec.choose, hEx.choose_spec.choose_spec.choose)
  else (0, 0)

/-- Definitional unfolding of `extractHydroCoeff`. -/
theorem extractHydroCoeff_def (a b : ℝ) (F : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ) :
    extractHydroCoeff a b F =
      @dite _ (F ∈ hydroAffineSubmodule a b) (Classical.propDecidable _)
        (fun hF ↦ let hEx := (mem_hydroAffineSubmodule_iff a b F).mp hF
          (hEx.choose_spec.choose, hEx.choose_spec.choose_spec.choose))
        (fun _ ↦ (0, 0)) := by classical rfl

/-- Concrete $(1+1)$-dimensional hydrodynamic Poisson bracket on functionals over
`C(ℝ, ℝ) × C(ℝ, ℝ)`. -/
noncomputable def hydroPoissonBracket (a b : ℝ)
    (F G : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ) (_ : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ :=
  let pF := extractHydroCoeff a b F
  let pG := extractHydroCoeff a b G
  hydroBracketPairing a b pF.1 pF.2 pG.1 pG.2

/-- Definitional unfolding of `hydroPoissonBracket`. -/
theorem hydroPoissonBracket_def (a b : ℝ) (F G : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ) :
    hydroPoissonBracket a b F G =
      fun _ ↦ hydroBracketPairing a b (extractHydroCoeff a b F).1
        (extractHydroCoeff a b F).2 (extractHydroCoeff a b G).1
        (extractHydroCoeff a b G).2 := rfl

/-- Evaluation of `hydroPoissonBracket` on a field configuration `u`. -/
theorem hydroPoissonBracket_apply (a b : ℝ) (F G : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ)
    (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    hydroPoissonBracket a b F G u =
      hydroBracketPairing a b (extractHydroCoeff a b F).1
        (extractHydroCoeff a b F).2 (extractHydroCoeff a b G).1
        (extractHydroCoeff a b G).2 := rfl

/-- Over a degenerate interval `[a, a]`, `hydroPoissonBracket` vanishes identically. -/
@[simp, grind =]
theorem hydroPoissonBracket_same (a : ℝ) (F G : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ) :
    hydroPoissonBracket a a F G = 0 := by ext u; simp [hydroPoissonBracket_apply]

private theorem extractHydroCoeff_spec {a b c : ℝ} {α β : ℝ → ℝ}
    (hα : IsPeriodicC1Coeff a b α) (hβ : IsPeriodicC1Coeff a b β) :
    EqOn (extractHydroCoeff a b (affineHydroFunctional a b c α β)).1 α
        (Ioo (min a b) (max a b)) ∧
      EqOn (extractHydroCoeff a b (affineHydroFunctional a b c α β)).2 β
        (Ioo (min a b) (max a b)) := by
  classical
  have hex : affineHydroFunctional a b c α β ∈ hydroAffineSubmodule a b :=
    (mem_hydroAffineSubmodule_iff a b _).mpr ⟨c, α, β, hα, hβ, rfl⟩
  have hdef : extractHydroCoeff a b (affineHydroFunctional a b c α β) =
      let hEx := (mem_hydroAffineSubmodule_iff a b _).mp hex
      (hEx.choose_spec.choose, hEx.choose_spec.choose_spec.choose) := by
    rw [extractHydroCoeff_def]; split_ifs; rfl
  rw [hdef]
  obtain ⟨hα', hβ', heq⟩ :=
    ((mem_hydroAffineSubmodule_iff a b _).mp hex).choose_spec.choose_spec.choose_spec
  exact affineHydroFunctional_coeff_eqOn_Ioo
    hα'.1.continuous hβ'.1.continuous hα.1.continuous hβ.1.continuous heq.symm

/-- Evaluation of `hydroPoissonBracket` on two periodic `C¹` affine hydrodynamic functionals. -/
theorem hydroPoissonBracket_affine {a b c₁ c₂ : ℝ} {α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hα₁ : IsPeriodicC1Coeff a b α₁) (hβ₁ : IsPeriodicC1Coeff a b β₁)
    (hα₂ : IsPeriodicC1Coeff a b α₂) (hβ₂ : IsPeriodicC1Coeff a b β₂)
    (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    hydroPoissonBracket a b (affineHydroFunctional a b c₁ α₁ β₁)
        (affineHydroFunctional a b c₂ α₂ β₂) u =
      hydroBracketPairing a b α₁ β₁ α₂ β₂ := by
  rw [hydroPoissonBracket_apply]
  obtain ⟨h1, h2⟩ := extractHydroCoeff_spec (c := c₁) hα₁ hβ₁
  obtain ⟨h3, h4⟩ := extractHydroCoeff_spec (c := c₂) hα₂ hβ₂
  exact hydroBracketPairing_congr_Ioo h1 h2 h3 h4

/-- `hydroPoissonBracket a b` is a genuine infinite-dimensional Poisson bracket on
`hydroAffineSubmodule a b` for all `a, b : ℝ`. -/
theorem isPoissonBracketOn_hydroPoissonBracket (a b : ℝ) :
    IsPoissonBracketOn (hydroAffineSubmodule a b) (hydroPoissonBracket a b) := by
  refine IsPoissonBracketOn.of_left_linear_skew_jacobi ?_ ?_ ?_ ?_
  · intro F _ G _
    rw [mem_hydroAffineSubmodule_iff]
    refine ⟨hydroBracketPairing a b (extractHydroCoeff a b F).1 (extractHydroCoeff a b F).2
      (extractHydroCoeff a b G).1 (extractHydroCoeff a b G).2, 0, 0,
      ⟨contDiff_const, rfl⟩, ⟨contDiff_const, rfl⟩, ?_⟩
    ext u; simp [hydroPoissonBracket_apply, affineHydroFunctional_apply]
  · intro r F₁ F₂ G hF₁ hF₂ hG
    rw [mem_hydroAffineSubmodule_iff] at hF₁ hF₂ hG
    rcases hF₁ with ⟨c₁, α₁, β₁, hα₁, hβ₁, rfl⟩
    rcases hF₂ with ⟨c₂, α₂, β₂, hα₂, hβ₂, rfl⟩
    rcases hG with ⟨cG, αG, βG, hαG, hβG, rfl⟩
    have hcomb : r • affineHydroFunctional a b c₁ α₁ β₁ + affineHydroFunctional a b c₂ α₂ β₂ =
        affineHydroFunctional a b (r * c₁ + c₂) (r • α₁ + α₂) (r • β₁ + β₂) := by
      rw [affineHydroFunctional_smul_eq (a := a) (b := b) (c := c₁) (α := α₁) (β := β₁),
        affineHydroFunctional_add_eq (hα₁.1.continuous.const_smul r)
          (hβ₁.1.continuous.const_smul r) hα₂.1.continuous hβ₂.1.continuous]
    have hα_comb : IsPeriodicC1Coeff a b (r • α₁ + α₂) :=
      ⟨(contDiff_const.mul hα₁.1).add hα₂.1, by simp [hα₁.2, hα₂.2]⟩
    have hβ_comb : IsPeriodicC1Coeff a b (r • β₁ + β₂) :=
      ⟨(contDiff_const.mul hβ₁.1).add hβ₂.1, by simp [hβ₁.2, hβ₂.2]⟩
    have hint₁ := ((hβ₁.1.continuous.mul (hαG.1.continuous_deriv le_rfl)).add
      (hα₁.1.continuous.mul (hβG.1.continuous_deriv le_rfl))).intervalIntegrable (μ := volume) a b
    have hint₂ := ((hβ₂.1.continuous.mul (hαG.1.continuous_deriv le_rfl)).add
      (hα₂.1.continuous.mul (hβG.1.continuous_deriv le_rfl))).intervalIntegrable (μ := volume) a b
    ext u
    rw [hcomb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hydroPoissonBracket_affine hα_comb hβ_comb hαG hβG u,
      hydroPoissonBracket_affine hα₁ hβ₁ hαG hβG u,
      hydroPoissonBracket_affine hα₂ hβ₂ hαG hβG u]
    exact hydroBracketPairing_smul_add_left hint₁ hint₂
  · intro F hF G hG
    rw [mem_hydroAffineSubmodule_iff] at hF hG
    rcases hF with ⟨cF, αF, βF, hαF, hβF, rfl⟩
    rcases hG with ⟨cG, αG, βG, hαG, hβG, rfl⟩
    ext u
    rw [Pi.neg_apply, hydroPoissonBracket_affine hαF hβF hαG hβG u,
      hydroPoissonBracket_affine hαG hβG hαF hβF u]
    exact hydroBracketPairing_skew hαF.1 hβF.1 hαG.1 hβG.1 hαF.2 hβF.2 hαG.2 hβG.2
  · intro F hF G hG H hH
    have hconst : ∀ (P Q R : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ),
        P ∈ hydroAffineSubmodule a b →
        hydroPoissonBracket a b P (hydroPoissonBracket a b Q R) = 0 := by
      intro P Q R hP
      rw [mem_hydroAffineSubmodule_iff] at hP
      rcases hP with ⟨cP, αP, βP, hαP, hβP, rfl⟩
      let K := hydroBracketPairing a b (extractHydroCoeff a b Q).1 (extractHydroCoeff a b Q).2
        (extractHydroCoeff a b R).1 (extractHydroCoeff a b R).2
      have hQR : hydroPoissonBracket a b Q R = affineHydroFunctional a b K 0 0 := by
        ext u; simp [hydroPoissonBracket_apply, affineHydroFunctional_apply, K]
      ext u
      rw [hQR, Pi.zero_apply,
        hydroPoissonBracket_affine (c₂ := K) (α₂ := 0) (β₂ := 0)
          hαP hβP ⟨contDiff_const, rfl⟩ ⟨contDiff_const, rfl⟩ u]
      exact hydroBracketPairing_zero_right a b αP βP
    rw [hconst F G H hF, hconst G H F hG, hconst H F G hH, add_zero, add_zero]

/-- Explicit trigonometric non-vacuity witness on `[0, 2π]`: `hydroPoissonBracket` takes the
nonzero value `2π` on periodic `C¹` affine functionals. -/
theorem hydroPoissonBracket_trig_witness :
    hydroPoissonBracket 0 (2 * Real.pi)
      (affineHydroFunctional 0 (2 * Real.pi) 0 Real.cos Real.sin)
      (affineHydroFunctional 0 (2 * Real.pi) 0 Real.cos (fun x ↦ -Real.sin x)) 0 =
      2 * Real.pi := by
  have hcos : IsPeriodicC1Coeff 0 (2 * Real.pi) Real.cos :=
    ⟨Real.contDiff_cos.of_le le_top, by simp⟩
  have hsin : IsPeriodicC1Coeff 0 (2 * Real.pi) Real.sin :=
    ⟨Real.contDiff_sin.of_le le_top, by simp⟩
  have hnsin : IsPeriodicC1Coeff 0 (2 * Real.pi) (fun x ↦ -Real.sin x) :=
    ⟨Real.contDiff_sin.neg.of_le le_top, by simp⟩
  rw [hydroPoissonBracket_affine hcos hsin hcos hnsin 0, hydroBracketPairing_def]
  have hint : (fun x : ℝ ↦ Real.sin x * deriv Real.cos x +
      Real.cos x * deriv (fun y ↦ -Real.sin y) x) = fun _ ↦ (-1 : ℝ) := by
    ext x
    have hderiv_nsin : deriv (fun y ↦ -Real.sin y) x = -Real.cos x :=
      (Real.hasDerivAt_sin x).neg.deriv
    rw [(Real.hasDerivAt_cos x).deriv, hderiv_nsin]
    have hpyth := Real.sin_sq_add_cos_sq x
    nlinarith
  rw [hint, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Nontriviality of the infinite-dimensional hydrodynamic Poisson structure on `[0, 2π]`. -/
theorem exists_nontrivial_hydroPoissonBracket :
    ∃ (a b : ℝ) (F G : (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ),
      a < b ∧ F ∈ hydroAffineSubmodule a b ∧ G ∈ hydroAffineSubmodule a b ∧
        hydroPoissonBracket a b F G ≠ 0 := by
  have hcos : IsPeriodicC1Coeff 0 (2 * Real.pi) Real.cos :=
    ⟨Real.contDiff_cos.of_le le_top, by simp⟩
  have hsin : IsPeriodicC1Coeff 0 (2 * Real.pi) Real.sin :=
    ⟨Real.contDiff_sin.of_le le_top, by simp⟩
  have hnsin : IsPeriodicC1Coeff 0 (2 * Real.pi) (fun x ↦ -Real.sin x) :=
    ⟨Real.contDiff_sin.neg.of_le le_top, by simp⟩
  refine ⟨0, 2 * Real.pi,
    affineHydroFunctional 0 (2 * Real.pi) 0 Real.cos Real.sin,
    affineHydroFunctional 0 (2 * Real.pi) 0 Real.cos (fun x ↦ -Real.sin x),
    by positivity,
    (mem_hydroAffineSubmodule_iff 0 (2 * Real.pi) _).mpr ⟨0, Real.cos, Real.sin, hcos, hsin, rfl⟩,
    (mem_hydroAffineSubmodule_iff 0 (2 * Real.pi) _).mpr
      ⟨0, Real.cos, fun x ↦ -Real.sin x, hcos, hnsin, rfl⟩,
    ?_⟩
  intro hzero
  have hval := congr_fun hzero 0
  rw [hydroPoissonBracket_trig_witness, Pi.zero_apply] at hval
  linarith [Real.pi_pos]

end HydrodynamicBracket

end Papers.arxiv_2503_19842
