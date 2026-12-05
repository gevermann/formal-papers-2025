module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import Papers.arxiv_2503_23516.Potentials

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Classical Free Energy, Continuous PDE Predicates, and Space-Time Regularity

This module formalizes the free-energy functionals, classical PDE solution predicates, and
space-time differentiation/regularity lemmas from Section 2 (`\label{sec:model}`) of the
Gompper--Schick--Zschocke microemulsion model:
1. **Free-energy functionals (`freeEnergy`, `freeEnergyOrig`)**: the auxiliary-variable free
   energy `E(φ, σ) = ∫_Ω (β f₀(φ) + (1 / 2) g(φ) ‖∇φ‖² + (λ / 2) σ²) dμ` and the original
   sixth-order free energy `E(φ) = ∫_Ω (β f₀(φ) + (1 / 2) g(φ) ‖∇φ‖² + (λ / 2) (Δφ)²) dμ`, with
   nonnegativity, zero-state evaluation, active separation witness, and equivalence
   `freeEnergy ... φ (-Δ φ) = freeEnergyOrig ... φ`.
2. **Original sixth-order PDE and coupled second-order system (`chemPotClassical`,
   `SolvesSixthOrderClassical`, `SolvesSystemClassical`)**: the variational chemical potential
   `δE / δφ = β f₀'(φ) + (1 / 2) g'(φ) ‖∇φ‖² - div(g(φ) ∇φ) + λ Δ(Δφ)`, homogeneous Neumann
   boundary conditions on `openPolyhedron ν c`, and the reduction
   `solvesSystemClassical_of_solvesSixthOrderClassical`.
3. **Space-time regularity and derivative commutation helpers**: joint `C^m` regularity of
   spatial gradients, Laplacians, chemical potentials, and time derivatives, together with
   time-derivative commutation with `∇` and `Δ`.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Classical free-energy functionals**: `freeEnergy`, `freeEnergy_def`, `freeEnergy_nonneg`,
  `freeEnergy_zero`, `freeEnergyOrig`, `freeEnergyOrig_def`, `freeEnergyOrig_eq_freeEnergy`,
  `freeEnergyOrig_nonneg`, `freeEnergy_witness`.
- **Sixth-order and coupled second-order PDE predicates**: `chemPotClassical`,
  `chemPotClassical_def`, `SolvesSixthOrderClassical`, `solvesSixthOrderClassical_def`,
  `SolvesSystemClassical`, `solvesSystemClassical_def`,
  `solvesSystemClassical_of_solvesSixthOrderClassical`.
- **Space-time regularity and derivative commutation**: `contDiffAt_timeDeriv`,
  `contDiffOn_spaceGradient_prod`, `contDiffOn_spaceLaplacian_prod`,
  `contDiffOn_chemPotClassical_prod`, `hasDerivAt_grad_eq_grad_timeDeriv`,
  `hasDerivAt_laplacian_eq_laplacian_timeDeriv`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 2 (`\label{sec:model}`, lines 85--241; `\label{eq:energy-orig}`,
  `\label{eq:6thorderPDE}`, `\label{eq:chem-pot}`, `\label{eq:bound-cond}`, `\label{eq:system}`,
  `\label{eq:energy}`)**: `freeEnergyOrig`, `freeEnergy`, `freeEnergyOrig_eq_freeEnergy`,
  `chemPotClassical`, `SolvesSixthOrderClassical`, `SolvesSystemClassical`,
  `solvesSystemClassical_of_solvesSixthOrderClassical`.
-/

@[expose] public section

noncomputable section

open Bornology InnerProductSpace Laplacian MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2503_23516

/-! ### Classical free-energy functionals -/

section ClassicalEnergy

section AuxiliaryEnergy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F]

/-- Total free energy functional `E(φ, σ) = ∫_Ω (β f₀(φ) + (1 / 2) g(φ) ‖∇φ‖² + (λ / 2) σ²) dμ`
in the auxiliary-variable formulation. -/
def freeEnergy (h0 β g2 g0 lam : ℝ) (mu : Measure F) (Omega : Opens F) (φ σ : F → ℝ) : ℝ :=
  ∫ x in (Omega : Set F), energyDensity h0 β g2 g0 lam (φ x) (∇ φ x) (σ x) ∂mu

/-- Definitional unfolding of `freeEnergy`. -/
theorem freeEnergy_def (h0 β g2 g0 lam : ℝ) (mu : Measure F) (Omega : Opens F) (φ σ : F → ℝ) :
    freeEnergy h0 β g2 g0 lam mu Omega φ σ =
      ∫ x in (Omega : Set F), energyDensity h0 β g2 g0 lam (φ x) (∇ φ x) (σ x) ∂mu :=
  rfl

/-- Nonnegativity of `freeEnergy` when `h0, β, g2, g0, lam ≥ 0`. -/
theorem freeEnergy_nonneg {h0 β g2 g0 lam : ℝ} (hh0 : 0 ≤ h0) (hβ : 0 ≤ β) (hg2 : 0 ≤ g2)
    (hg0 : 0 ≤ g0) (hlam : 0 ≤ lam) (mu : Measure F) (Omega : Opens F) (φ σ : F → ℝ) :
    0 ≤ freeEnergy h0 β g2 g0 lam mu Omega φ σ := by
  rw [freeEnergy_def]
  exact integral_nonneg fun x ↦
    energyDensity_nonneg hh0 hβ hg2 hg0 hlam (φ x) (∇ φ x) (σ x)

/-- Evaluation of `freeEnergy` at the identically zero state (equals `0` when `μ(Ω) = ∞` by
Mathlib's `Measure.real` convention). -/
@[simp]
theorem freeEnergy_zero (h0 β g2 g0 lam : ℝ) (mu : Measure F) (Omega : Opens F) :
    freeEnergy h0 β g2 g0 lam mu Omega 0 0 = mu.real (Omega : Set F) * (β * h0) := by
  rw [freeEnergy_def]
  simp [smul_eq_mul]

end AuxiliaryEnergy

section OriginalEnergy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F]

/-- Original sixth-order free-energy functional
`E(φ) = ∫_Ω (β f₀(φ) + (1 / 2) g(φ) ‖∇φ‖² + (λ / 2) (Δφ)²) dμ`. -/
def freeEnergyOrig (h0 β g2 g0 lam : ℝ) (mu : Measure F) (Omega : Opens F) (φ : F → ℝ) : ℝ :=
  ∫ x in (Omega : Set F), energyDensity h0 β g2 g0 lam (φ x) (∇ φ x) (Δ φ x) ∂mu

/-- Definitional unfolding of `freeEnergyOrig`. -/
theorem freeEnergyOrig_def (h0 β g2 g0 lam : ℝ) (mu : Measure F) (Omega : Opens F) (φ : F → ℝ) :
    freeEnergyOrig h0 β g2 g0 lam mu Omega φ =
      ∫ x in (Omega : Set F), energyDensity h0 β g2 g0 lam (φ x) (∇ φ x) (Δ φ x) ∂mu :=
  rfl

/-- Equivalence `freeEnergy ... φ (-Δ φ) = freeEnergyOrig ... φ` relating the split and original
free energies. -/
theorem freeEnergyOrig_eq_freeEnergy (h0 β g2 g0 lam : ℝ) (mu : Measure F) (Omega : Opens F)
    (φ : F → ℝ) :
    freeEnergy h0 β g2 g0 lam mu Omega φ (-Δ φ) =
      freeEnergyOrig h0 β g2 g0 lam mu Omega φ := by
  rw [freeEnergy_def, freeEnergyOrig_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [energyDensity_def]

/-- Nonnegativity of `freeEnergyOrig` when `h0, β, g2, g0, lam ≥ 0`. -/
theorem freeEnergyOrig_nonneg {h0 β g2 g0 lam : ℝ} (hh0 : 0 ≤ h0) (hβ : 0 ≤ β) (hg2 : 0 ≤ g2)
    (hg0 : 0 ≤ g0) (hlam : 0 ≤ lam) (mu : Measure F) (Omega : Opens F) (φ : F → ℝ) :
    0 ≤ freeEnergyOrig h0 β g2 g0 lam mu Omega φ := by
  rw [← freeEnergyOrig_eq_freeEnergy]
  exact freeEnergy_nonneg hh0 hβ hg2 hg0 hlam mu Omega φ (-Δ φ)

end OriginalEnergy

/-- Active separation witness for `freeEnergy` on the unit interval `(0, 1)`:
`(φ = 1, σ = 0)` attains `0` free energy while `(φ = 0, σ = 0)` has strictly positive free energy
when `h0 > 0`, `β > 0`. -/
theorem freeEnergy_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := polyhedronBox (fun _ ↦ 0) (fun _ ↦ 1)
    freeEnergy 1 1 1 1 1 volume Ω (fun _ ↦ 1) 0 = 0 ∧
      0 < freeEnergy 1 1 1 1 1 volume Ω 0 0 := by
  intro Ω
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_polyhedronBox _ _
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hbdd.isCompact_closure.measure_lt_top
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_polyhedronBox fun _ ↦ zero_lt_one
  have hpos_vol : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
  refine ⟨?_, ?_⟩
  · rw [freeEnergy_def]
    have hgrad1 : ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = 0 := gradient_const' (1 : ℝ)
    simp [hgrad1, energyDensity_def]
  · rw [freeEnergy_zero]
    positivity

end ClassicalEnergy

/-! ### Continuous sixth-order and coupled second-order PDE predicates -/

section ContinuousSystem

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*}

/-- Classical chemical potential (variational derivative `δE / δφ`) in the sixth-order
microemulsion model:
`β f₀'(φ) + (1 / 2) g'(φ) ‖∇φ‖² - div(g(φ) ∇φ) + λ Δ(Δφ)`. -/
def chemPotClassical (h0 β g2 g0 lam : ℝ) (φ : F → ℝ) (x : F) : ℝ :=
  β * f0Deriv h0 (φ x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ x) * ‖∇ φ x‖ ^ 2 -
    LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ y) • ∇ φ y) x : F →ₗ[ℝ] F) +
    lam * Δ (Δ φ) x

/-- Definitional unfolding of `chemPotClassical`. -/
theorem chemPotClassical_def (h0 β g2 g0 lam : ℝ) (φ : F → ℝ) (x : F) :
    chemPotClassical h0 β g2 g0 lam φ x =
      β * f0Deriv h0 (φ x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ x) * ‖∇ φ x‖ ^ 2 -
        LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ y) • ∇ φ y) x : F →ₗ[ℝ] F) +
        lam * Δ (Δ φ) x :=
  rfl

/-- Predicate asserting that `φ` classically solves the original sixth-order Cahn--Hilliard-type
microemulsion PDE `φ_t - M Δ(δE / δφ) = 0` on `openPolyhedron ν c` over time set `I`, together
with the three homogeneous Neumann boundary conditions
`⟪∇(δE / δφ), νᵢ⟫ = ⟪g(φ) ∇φ - λ ∇(Δφ), νᵢ⟫ = ⟪∇φ, νᵢ⟫ = 0` on every facet
`polyhedronFacet ν c i`. -/
def SolvesSixthOrderClassical (h0 β g2 g0 lam M : ℝ) (ν : ι → F) (c : ι → ℝ) (I : Set ℝ)
    (φ : ℝ → F → ℝ) : Prop :=
  ∀ t ∈ I,
    (∀ x ∈ openPolyhedron ν c,
      deriv (fun s ↦ φ s x) t - M * Δ (chemPotClassical h0 β g2 g0 lam (φ t)) x = 0) ∧
    (∀ i : ι, ∀ x ∈ polyhedronFacet ν c i,
      ⟪∇ (chemPotClassical h0 β g2 g0 lam (φ t)) x, ν i⟫_ℝ = 0 ∧
      ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x - lam • ∇ (Δ (φ t)) x, ν i⟫_ℝ = 0 ∧
      ⟪∇ (φ t) x, ν i⟫_ℝ = 0)

/-- Definitional unfolding of `SolvesSixthOrderClassical`. -/
theorem solvesSixthOrderClassical_def (h0 β g2 g0 lam M : ℝ) (ν : ι → F) (c : ι → ℝ)
    (I : Set ℝ) (φ : ℝ → F → ℝ) :
    SolvesSixthOrderClassical h0 β g2 g0 lam M ν c I φ ↔
      ∀ t ∈ I,
        (∀ x ∈ openPolyhedron ν c,
          deriv (fun s ↦ φ s x) t - M * Δ (chemPotClassical h0 β g2 g0 lam (φ t)) x = 0) ∧
        (∀ i : ι, ∀ x ∈ polyhedronFacet ν c i,
          ⟪∇ (chemPotClassical h0 β g2 g0 lam (φ t)) x, ν i⟫_ℝ = 0 ∧
          ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x - lam • ∇ (Δ (φ t)) x, ν i⟫_ℝ = 0 ∧
          ⟪∇ (φ t) x, ν i⟫_ℝ = 0) :=
  Iff.rfl

/-- Predicate asserting that `(φ, μ, σ)` classically solves the coupled second-order microemulsion
PDE system on `openPolyhedron ν c` over time set `I`, together with the three homogeneous Neumann
boundary conditions on every boundary facet `polyhedronFacet ν c i`. -/
def SolvesSystemClassical (h0 β g2 g0 lam M : ℝ) (ν : ι → F) (c : ι → ℝ) (I : Set ℝ)
    (φ μ σ : ℝ → F → ℝ) : Prop :=
  ∀ t ∈ I,
    (∀ x ∈ openPolyhedron ν c, deriv (fun s ↦ φ s x) t - M * Δ (μ t) x = 0) ∧
    (∀ x ∈ openPolyhedron ν c,
      β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2 -
        LinearMap.trace ℝ F
          (fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ t y) • ∇ (φ t) y) x : F →ₗ[ℝ] F) -
        lam * Δ (σ t) x = μ t x) ∧
    (∀ x ∈ openPolyhedron ν c, σ t x = -Δ (φ t) x) ∧
    (∀ i : ι, ∀ x ∈ polyhedronFacet ν c i,
      ⟪∇ (μ t) x, ν i⟫_ℝ = 0 ∧
      ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x + lam • ∇ (σ t) x, ν i⟫_ℝ = 0 ∧
      ⟪∇ (φ t) x, ν i⟫_ℝ = 0)

/-- Definitional unfolding of `SolvesSystemClassical`. -/
theorem solvesSystemClassical_def (h0 β g2 g0 lam M : ℝ) (ν : ι → F) (c : ι → ℝ) (I : Set ℝ)
    (φ μ σ : ℝ → F → ℝ) :
    SolvesSystemClassical h0 β g2 g0 lam M ν c I φ μ σ ↔
      ∀ t ∈ I,
        (∀ x ∈ openPolyhedron ν c, deriv (fun s ↦ φ s x) t - M * Δ (μ t) x = 0) ∧
        (∀ x ∈ openPolyhedron ν c,
          β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2 -
            LinearMap.trace ℝ F
              (fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ t y) • ∇ (φ t) y) x : F →ₗ[ℝ] F) -
            lam * Δ (σ t) x = μ t x) ∧
        (∀ x ∈ openPolyhedron ν c, σ t x = -Δ (φ t) x) ∧
        (∀ i : ι, ∀ x ∈ polyhedronFacet ν c i,
          ⟪∇ (μ t) x, ν i⟫_ℝ = 0 ∧
          ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x + lam • ∇ (σ t) x, ν i⟫_ℝ = 0 ∧
          ⟪∇ (φ t) x, ν i⟫_ℝ = 0) :=
  Iff.rfl

/-- Every classical solution `φ` of the sixth-order microemulsion PDE yields a classical
solution `(φ, δE / δφ, -Δφ)` of the coupled second-order system `SolvesSystemClassical`. -/
theorem solvesSystemClassical_of_solvesSixthOrderClassical {h0 β g2 g0 lam M : ℝ}
    {ν : ι → F} {c : ι → ℝ} {I : Set ℝ} {φ : ℝ → F → ℝ}
    (hsol : SolvesSixthOrderClassical h0 β g2 g0 lam M ν c I φ) :
    SolvesSystemClassical h0 β g2 g0 lam M ν c I φ
      (fun t ↦ chemPotClassical h0 β g2 g0 lam (φ t)) (fun t ↦ -Δ (φ t)) := by
  intro t ht
  obtain ⟨hPDE, hBC⟩ := hsol t ht
  refine ⟨hPDE, ?_, fun x _ ↦ rfl, fun i x hx ↦ ?_⟩
  · intro x _
    dsimp only
    rw [chemPotClassical_def, laplacian_neg]
    simp only [Pi.neg_apply, mul_neg, sub_neg_eq_add]
  · obtain ⟨hbc1, hbc2, hbc3⟩ := hBC i x hx
    refine ⟨hbc1, ?_, hbc3⟩
    have hgrad_neg : ∇ (-Δ (φ t)) x = -∇ (Δ (φ t)) x := TauCeti.gradient_neg
    rw [hgrad_neg, smul_neg, ← sub_eq_add_neg]
    exact hbc2

end ContinuousSystem

/-! ### Space-time regularity and derivative commutation helpers -/

section SpaceTimeHelpers

section NormedSpaceHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma contDiffOn_spaceFDeriv_prod {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : ℝ → F → G} {W : Set (ℝ × F)} (hW : IsOpen W) {m : ℕ}
    (hψ : ContDiffOn ℝ (m + 1) (Function.uncurry ψ) W) :
    ContDiffOn ℝ m (fun z : ℝ × F ↦ fderiv ℝ (ψ z.1) z.2) W := by
  let inrCLM : F →L[ℝ] ℝ × F := ContinuousLinearMap.inr ℝ ℝ F
  let L : ((ℝ × F) →L[ℝ] G) →L[ℝ] (F →L[ℝ] G) := ContinuousLinearMap.precomp G inrCLM
  have hDf : ContDiffOn ℝ m (fderiv ℝ (Function.uncurry ψ)) W :=
    hψ.fderiv_of_isOpen hW le_rfl
  have hcomp : ContDiffOn ℝ m (fun z : ℝ × F ↦ L (fderiv ℝ (Function.uncurry ψ) z)) W :=
    L.contDiff.comp_contDiffOn hDf
  refine hcomp.congr fun ⟨s, x⟩ hz ↦ ?_
  have hinr : HasFDerivAt (fun y : F ↦ (s, y)) inrCLM x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have hdiff : DifferentiableAt ℝ (Function.uncurry ψ) (s, x) :=
    (hψ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by positivity)
  have hfd : fderiv ℝ (ψ s) x = (fderiv ℝ (Function.uncurry ψ) (s, x)).comp inrCLM :=
    (hdiff.hasFDerivAt.comp x hinr).fderiv
  simp only [L, ContinuousLinearMap.precomp_apply, hfd]

private lemma time_deriv_eq_fderiv_fst {φ : ℝ → F → ℝ} {W : Set (ℝ × F)}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hφ : ContDiffOn ℝ n (Function.uncurry φ) W) {t : ℝ} {x : F} (htx : (t, x) ∈ W) :
    deriv (fun s ↦ φ s x) t = fderiv ℝ (Function.uncurry φ) (t, x) (1, 0) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (t, x) :=
    (hφ.contDiffAt (hW.mem_nhds htx)).differentiableAt (lt_of_lt_of_le one_pos hn).ne'
  have hinl : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hinl).deriv

private lemma fderiv_snd_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : ℝ × F → G} {t : ℝ} {y : F} (hH : DifferentiableAt ℝ H (t, y)) (v : F) :
    fderiv ℝ (fun w ↦ H (t, w)) y v = fderiv ℝ H (t, y) (0, v) := by
  have hinr : HasFDerivAt (fun w : F ↦ (t, w)) (ContinuousLinearMap.inr ℝ ℝ F) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  have hfd : fderiv ℝ (fun w ↦ H (t, w)) y =
      (fderiv ℝ H (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ F) :=
    (hH.hasFDerivAt.comp y hinr).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  rfl

private lemma fderiv_fderiv_apply_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : G → ℝ} {p v w : G} (hg : DifferentiableAt ℝ (fderiv ℝ g) p) :
    fderiv ℝ (fun z ↦ fderiv ℝ g z v) p w = fderiv ℝ (fderiv ℝ g) p w v := by
  rw [(hg.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simp [ContinuousLinearMap.comp_zero]

/-- Spatial `C^m` regularity at `x` of the time derivative `y ↦ deriv (fun s ↦ φ s y) t` when
`φ : ℝ → F → ℝ` is jointly `C^(m + 1)` on an open set `W ⊆ ℝ × F` containing `(t, x)`. -/
theorem contDiffAt_timeDeriv {φ : ℝ → F → ℝ} {W : Set (ℝ × F)} (hW : IsOpen W)
    {m : ℕ} (hφ : ContDiffOn ℝ (m + 1) (Function.uncurry φ) W) {t : ℝ} {x : F} (htx : (t, x) ∈ W) :
    ContDiffAt ℝ m (fun y ↦ deriv (fun s ↦ φ s y) t) x := by
  let U : Set F := {y | (t, y) ∈ W}
  have hU : IsOpen U := hW.preimage (continuous_const.prodMk continuous_id)
  have hDf : ContDiffOn ℝ m (fderiv ℝ (Function.uncurry φ)) W :=
    hφ.fderiv_of_isOpen hW le_rfl
  have h_pt : ContDiffAt ℝ m (fun y ↦ fderiv ℝ (Function.uncurry φ) (t, y) (1, 0)) x := by
    have hcomp := hDf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y (hy : y ∈ U) ↦ hy)
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : F))).contDiff.comp_contDiffOn
      hcomp).contDiffAt (hU.mem_nhds htx)
  refine h_pt.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds htx] with y hy
  exact time_deriv_eq_fderiv_fst hW (by norm_cast; omega) hφ hy

end NormedSpaceHelpers

section InnerProductHelpers

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Joint space-time `C^m` regularity on an open set `W ⊆ ℝ × F` of the spatial gradient
`z ↦ ∇ (φ z.1) z.2` when `φ` is jointly `C^(m + 1)` on `W`. -/
theorem contDiffOn_spaceGradient_prod {φ : ℝ → F → ℝ} {W : Set (ℝ × F)}
    (hW : IsOpen W) {m : ℕ} (hφ : ContDiffOn ℝ (m + 1) (Function.uncurry φ) W) :
    ContDiffOn ℝ m (fun z : ℝ × F ↦ ∇ (φ z.1) z.2) W := by
  let L : (F →L[ℝ] ℝ) →L[ℝ] F :=
    (toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfd : ContDiffOn ℝ m (fun z : ℝ × F ↦ fderiv ℝ (φ z.1) z.2) W :=
    contDiffOn_spaceFDeriv_prod hW hφ
  exact (L.contDiff.comp_contDiffOn hfd).congr fun ⟨s, x⟩ _ ↦ rfl

/-- Commutation of the time derivative and spatial gradient at `(t, x) ∈ W`: if `φ` is jointly
`C²` on an open set `W ⊆ ℝ × F`, then `s ↦ ∇ (φ s) x` has derivative
`∇ (fun y ↦ deriv (fun s ↦ φ s y) t) x` at `t`. -/
theorem hasDerivAt_grad_eq_grad_timeDeriv {φ : ℝ → F → ℝ} {W : Set (ℝ × F)}
    (hW : IsOpen W) (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) W) {t : ℝ} {x : F}
    (htx : (t, x) ∈ W) :
    HasDerivAt (fun s ↦ ∇ (φ s) x) (∇ (fun y ↦ deriv (fun s ↦ φ s y) t) x) t := by
  set Φ := Function.uncurry φ
  have hΦ2 : ContDiffAt ℝ 2 Φ (t, x) := hφ.contDiffAt (hW.mem_nhds htx)
  have hsymm : IsSymmSndFDerivAt ℝ Φ (t, x) := hΦ2.isSymmSndFDerivAt (by norm_num)
  have hU_mem : ∀ᶠ y in 𝓝 x, (t, y) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds htx)
  let H : ℝ × F → ℝ := fun z ↦ fderiv ℝ Φ z (1, 0)
  have hderiv_phi : (fun y ↦ deriv (fun s ↦ φ s y) t) =ᶠ[𝓝 x] fun y ↦ H (t, y) := by
    filter_upwards [hU_mem] with y hy
    exact time_deriv_eq_fderiv_fst hW (by norm_num) hφ hy
  let g_s : ℝ → (ℝ × F) →L[ℝ] ℝ := fun s ↦ fderiv ℝ Φ (s, x)
  have hDΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (t, x) :=
    (hΦ2.fderiv_right (le_refl 2)).differentiableAt one_ne_zero
  have hgs : HasDerivAt g_s (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0)) t :=
    hDΦ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  let inrCLM : F →L[ℝ] ℝ × F := ContinuousLinearMap.inr ℝ ℝ F
  let toF : (F →L[ℝ] ℝ) →L[ℝ] F :=
    (toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L : ((ℝ × F) →L[ℝ] ℝ) →L[ℝ] F :=
    toF.comp (ContinuousLinearMap.precomp ℝ inrCLM)
  have hgrad_eq : ∀ᶠ s in 𝓝 t, ∇ (φ s) x = L (g_s s) := by
    have hs_mem : ∀ᶠ s in 𝓝 t, (s, x) ∈ W :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds htx)
    filter_upwards [hs_mem] with s hs
    have hdiff : DifferentiableAt ℝ Φ (s, x) :=
      (hφ.contDiffAt (hW.mem_nhds hs)).differentiableAt (by norm_num)
    have hinr : HasFDerivAt (fun y : F ↦ (s, y)) inrCLM x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have hfd : fderiv ℝ (φ s) x = (fderiv ℝ Φ (s, x)).comp inrCLM :=
      (hdiff.hasFDerivAt.comp x hinr).fderiv
    simp [L, toF, g_s, _root_.gradient, hfd]
  have hL : HasDerivAt (fun s ↦ L (g_s s)) (L (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0))) t :=
    L.hasFDerivAt.comp_hasDerivAt t hgs
  have hL_eq : L (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0)) =
      ∇ (fun y ↦ deriv (fun s ↦ φ s y) t) x := by
    apply ext_inner_right ℝ
    intro v
    rw [hderiv_phi.gradient_eq]
    have hH_fd : fderiv ℝ (fun y ↦ H (t, y)) x v =
        fderiv ℝ (fderiv ℝ Φ) (t, x) (0, v) (1, 0) := by
      rw [fderiv_snd_apply (hDΦ.clm_apply (differentiableAt_const _)) v,
        fderiv_fderiv_apply_eq hDΦ]
    rw [inner_gradient_left, hH_fd, ← hsymm.eq (1, 0) (0, v)]
    change ⟪(toDual ℝ F).symm ((fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0)).comp inrCLM), v⟫_ℝ = _
    rw [toDual_symm_apply, ContinuousLinearMap.comp_apply]
    rfl
  rw [← hL_eq]
  exact hL.congr_of_eventuallyEq hgrad_eq

end InnerProductHelpers

section FiniteDimHelpers

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Joint space-time `C^m` regularity on an open set `W ⊆ ℝ × F` of the spatial Laplacian
`z ↦ Δ (ψ z.1) z.2` when `ψ` is jointly `C^(m + 2)` on `W`. -/
theorem contDiffOn_spaceLaplacian_prod {ψ : ℝ → F → ℝ} {W : Set (ℝ × F)}
    (hW : IsOpen W) {m : ℕ} (hψ : ContDiffOn ℝ (m + 2) (Function.uncurry ψ) W) :
    ContDiffOn ℝ m (fun z : ℝ × F ↦ Δ (ψ z.1) z.2) W := by
  have h1 : ContDiffOn ℝ (m + 1) (fun z : ℝ × F ↦ fderiv ℝ (ψ z.1) z.2) W :=
    contDiffOn_spaceFDeriv_prod hW (m := m + 1)
      (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hψ)
  have h2 : ContDiffOn ℝ m (fun z : ℝ × F ↦ fderiv ℝ (fderiv ℝ (ψ z.1)) z.2) W :=
    contDiffOn_spaceFDeriv_prod hW (m := m) (ψ := fun s y ↦ fderiv ℝ (ψ s) y) h1
  exact ((TauCeti.traceL (E := F) (F := ℝ)).contDiff.comp_contDiffOn h2).congr fun ⟨s, x⟩ _ ↦
    TauCeti.laplacian_eq_traceL (ψ s) x

/-- Joint space-time `C²` regularity on an open set `W ⊆ ℝ × F` of the classical chemical potential
`chemPotClassical h0 β g2 g0 lam (φ t) x` when `φ` is jointly `C⁶` on `W`. -/
theorem contDiffOn_chemPotClassical_prod (h0 β g2 g0 lam : ℝ) {φ : ℝ → F → ℝ}
    {W : Set (ℝ × F)} (hW : IsOpen W) (hφ : ContDiffOn ℝ 6 (Function.uncurry φ) W) :
    ContDiffOn ℝ 2 (Function.uncurry (fun t ↦ chemPotClassical h0 β g2 g0 lam (φ t))) W := by
  have hφ5 : ContDiffOn ℝ 5 (Function.uncurry φ) W := hφ.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 (Function.uncurry φ) W := hφ.of_le (by norm_num)
  have hgrad5 : ContDiffOn ℝ 5 (fun z : ℝ × F ↦ ∇ (φ z.1) z.2) W :=
    contDiffOn_spaceGradient_prod hW (m := 5) hφ
  have hgrad2 : ContDiffOn ℝ 2 (fun z : ℝ × F ↦ ∇ (φ z.1) z.2) W := hgrad5.of_le (by norm_num)
  have hf0 : ContDiffOn ℝ 2 (fun z : ℝ × F ↦ β * f0Deriv h0 (Function.uncurry φ z)) W := by
    simp_rw [f0Deriv_expanded]
    refine contDiffOn_const.mul ?_
    exact ((contDiffOn_const.mul (hφ2.pow 5)).add
      (contDiffOn_const.mul (hφ2.pow 3))).add (contDiffOn_const.mul hφ2)
  have hg2_term : ContDiffOn ℝ 2
      (fun z : ℝ × F ↦ (1 / 2 : ℝ) * gCoeffDeriv g2 (Function.uncurry φ z) *
        ‖∇ (φ z.1) z.2‖ ^ 2) W := by
    have hgd : ContDiffOn ℝ 2 (fun z : ℝ × F ↦ gCoeffDeriv g2 (Function.uncurry φ z)) W := by
      simp_rw [gCoeffDeriv_def]
      exact contDiffOn_const.mul hφ2
    have hnsq : ContDiffOn ℝ 2 (fun z : ℝ × F ↦ ‖∇ (φ z.1) z.2‖ ^ 2) W := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact hgrad2.inner ℝ hgrad2
    exact (contDiffOn_const.mul hgd).mul hnsq
  have hdiv : ContDiffOn ℝ 2
      (fun z : ℝ × F ↦ LinearMap.trace ℝ F
        (fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ z.1 y) • ∇ (φ z.1) y) z.2 : F →ₗ[ℝ] F)) W := by
    let Ψ : ℝ → F → F := fun s y ↦ gCoeff g2 g0 (φ s y) • ∇ (φ s) y
    have hΨ5 : ContDiffOn ℝ 5 (Function.uncurry Ψ) W := by
      have hg5 : ContDiffOn ℝ 5 (fun z : ℝ × F ↦ gCoeff g2 g0 (Function.uncurry φ z)) W := by
        simp_rw [gCoeff_def]
        exact (contDiffOn_const.mul (hφ5.pow 2)).add contDiffOn_const
      exact hg5.smul hgrad5
    have hDΨ : ContDiffOn ℝ 2 (fun z : ℝ × F ↦ fderiv ℝ (Ψ z.1) z.2) W :=
      (contDiffOn_spaceFDeriv_prod hW (m := 4) hΨ5).of_le (by norm_num)
    let b := stdOrthonormalBasis ℝ F
    let trCLM : (F →L[ℝ] F) →L[ℝ] ℝ :=
      ∑ k, (innerSL ℝ (b k)).comp (ContinuousLinearMap.apply ℝ F (b k))
    refine (trCLM.contDiff.comp_contDiffOn hDΨ).congr fun ⟨s, x⟩ _ ↦ ?_
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp [trCLM, Ψ]
  have hΔφ4 : ContDiffOn ℝ 4 (fun z : ℝ × F ↦ Δ (φ z.1) z.2) W :=
    contDiffOn_spaceLaplacian_prod hW (m := 4) hφ
  have hΔΔφ2 : ContDiffOn ℝ 2 (fun z : ℝ × F ↦ lam * Δ (Δ (φ z.1)) z.2) W :=
    contDiffOn_const.mul
      (contDiffOn_spaceLaplacian_prod hW (m := 2) (ψ := fun s y ↦ Δ (φ s) y) hΔφ4)
  refine (((hf0.add hg2_term).sub hdiv).add hΔΔφ2).congr fun ⟨s, x⟩ _ ↦ ?_
  simp [chemPotClassical_def]

/-- Commutation of the time derivative and spatial Laplacian at `(t, x) ∈ W`: if `φ` is jointly
`C³` on an open set `W ⊆ ℝ × F`, then `s ↦ Δ (φ s) x` has derivative
`Δ (fun y ↦ deriv (fun s ↦ φ s y) t) x` at `t`. -/
theorem hasDerivAt_laplacian_eq_laplacian_timeDeriv {φ : ℝ → F → ℝ} {W : Set (ℝ × F)}
    (hW : IsOpen W) (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) W) {t : ℝ} {x : F}
    (htx : (t, x) ∈ W) :
    HasDerivAt (fun s ↦ Δ (φ s) x) (Δ (fun y ↦ deriv (fun s ↦ φ s y) t) x) t := by
  set Φ := Function.uncurry φ
  set b := stdOrthonormalBasis ℝ F
  let H : ℝ × F → ℝ := fun z ↦ fderiv ℝ Φ z (1, 0)
  have hΦ3 : ContDiffAt ℝ 3 Φ (t, x) := hφ.contDiffAt (hW.mem_nhds htx)
  have hH_ev : (fun y ↦ deriv (fun s ↦ φ s y) t) =ᶠ[𝓝 x] fun y ↦ H (t, y) := by
    have hU : ∀ᶠ y in 𝓝 x, (t, y) ∈ W :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds htx)
    filter_upwards [hU] with y hy
    exact time_deriv_eq_fderiv_fst hW (by norm_num) hφ hy
  have hHt_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ H (t, y))) x := by
    have hH2 : ContDiffAt ℝ 2 (fun y ↦ H (t, y)) x := by
      have hcomp : ContDiffAt ℝ 2 H (t, x) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : F))).contDiff.comp_contDiffAt (t, x)
          (hΦ3.fderiv_right le_rfl)
      exact hcomp.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact (hH2.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hΔ_time : Δ (fun y ↦ deriv (fun s ↦ φ s y) t) x =
      ∑ k, fderiv ℝ (fun y ↦ fderiv ℝ H (t, y) (0, b k)) x (b k) := by
    have hΔ_congr : Δ (fun y ↦ deriv (fun s ↦ φ s y) t) x = Δ (fun y ↦ H (t, y)) x :=
      (laplacian_congr_nhds hH_ev).self_of_nhds
    rw [hΔ_congr, laplacian_eq_sum_fderiv_fderiv_apply b hHt_diff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfev : (fun y ↦ fderiv ℝ (fun w ↦ H (t, w)) y (b k)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ H (t, y) (0, b k) := by
      have hH_at : ContDiffAt ℝ 2 H (t, x) :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : F))).contDiff.comp_contDiffAt (t, x)
          (hΦ3.fderiv_right le_rfl))
      have hcomp_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 H (t, y) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (hH_at.eventually (by norm_num))
      filter_upwards [hcomp_nhds] with y hy
      exact fderiv_snd_apply (hy.differentiableAt (by norm_num)) (b k)
    rw [hfev.fderiv_eq]
  have hterm : ∀ k, HasDerivAt
      (fun s ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ s) y (b k)) x (b k))
      (fderiv ℝ (fun y ↦ fderiv ℝ H (t, y) (0, b k)) x (b k)) t := by
    intro k
    let G : ℝ × F → ℝ := fun z ↦ fderiv ℝ Φ z (0, b k)
    have hG2 : ContDiffAt ℝ 2 G (t, x) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), b k)).contDiff.comp_contDiffAt (t, x)
        (hΦ3.fderiv_right le_rfl)
    have hDG : DifferentiableAt ℝ (fderiv ℝ G) (t, x) :=
      (hG2.fderiv_right le_rfl).differentiableAt one_ne_zero
    have hG_ev : (fun z ↦ fderiv ℝ G z (1, 0)) =ᶠ[𝓝 (t, x)] fun z ↦ fderiv ℝ H z (0, b k) := by
      filter_upwards [hΦ3.eventually (by norm_num)] with z hz
      have hsymm_z : IsSymmSndFDerivAt ℝ Φ z :=
        (hz.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by norm_num)
      have hzD : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
        (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [fderiv_fderiv_apply_eq hzD, fderiv_fderiv_apply_eq hzD, hsymm_z.eq (1, 0) (0, b k)]
    have hG_der : HasDerivAt (fun s ↦ fderiv ℝ G (s, x) (0, b k))
        (fderiv ℝ (fderiv ℝ G) (t, x) (1, 0) (0, b k)) t := by
      have hg1 : HasFDerivAt (fun z ↦ fderiv ℝ G z (0, b k))
          ((fderiv ℝ (fderiv ℝ G) (t, x)).flip (0, b k)) (t, x) :=
        (hDG.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv
          (by rw [ContinuousLinearMap.comp_zero, zero_add])
      have hinl : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact hg1.comp_hasDerivAt t hinl
    have hG_congr : (fun s ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ s) y (b k)) x (b k)) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ G (s, x) (0, b k) := by
      have hΦ_s : ∀ᶠ s in 𝓝 t, (s, x) ∈ W :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds htx)
      filter_upwards [hΦ_s] with s hs
      have hUy : ∀ᶠ y in 𝓝 x, (s, y) ∈ W :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds hs)
      have hfeq : (fun y ↦ fderiv ℝ (φ s) y (b k)) =ᶠ[𝓝 x] fun y ↦ G (s, y) := by
        filter_upwards [hUy] with y hy
        exact fderiv_snd_apply ((hφ.contDiffAt (hW.mem_nhds hy)).differentiableAt (by norm_num))
          (b k)
      rw [hfeq.fderiv_eq]
      have hG_s : DifferentiableAt ℝ G (s, x) :=
        (((hφ.contDiffAt (hW.mem_nhds hs)).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).differentiableAt one_ne_zero
      exact fderiv_snd_apply hG_s (b k)
    have h_val_eq : fderiv ℝ (fderiv ℝ G) (t, x) (1, 0) (0, b k) =
        fderiv ℝ (fun y ↦ fderiv ℝ H (t, y) (0, b k)) x (b k) := by
      have hsymm_G : IsSymmSndFDerivAt ℝ G (t, x) := hG2.isSymmSndFDerivAt (by norm_num)
      have hH2 : ContDiffAt ℝ 2 H (t, x) :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : F))).contDiff.comp_contDiffAt (t, x)
          (hΦ3.fderiv_right le_rfl))
      have hDH : DifferentiableAt ℝ (fderiv ℝ H) (t, x) :=
        (hH2.fderiv_right le_rfl).differentiableAt one_ne_zero
      have hC : fderiv ℝ (fun y ↦ fderiv ℝ H (t, y) (0, b k)) x (b k) =
          fderiv ℝ (fderiv ℝ H) (t, x) (0, b k) (0, b k) := by
        rw [fderiv_snd_apply (H := fun z ↦ fderiv ℝ H z (0, b k))
            (hDH.clm_apply (differentiableAt_const _)) (b k),
          fderiv_fderiv_apply_eq hDH]
      rw [hsymm_G.eq (1, 0) (0, b k), ← fderiv_fderiv_apply_eq hDG, hG_ev.fderiv_eq,
        fderiv_fderiv_apply_eq hDH, hC]
    rw [← h_val_eq]
    exact hG_der.congr_of_eventuallyEq hG_congr
  have hΔ_s : (fun s ↦ Δ (φ s) x) =ᶠ[𝓝 t]
      fun s ↦ ∑ k, fderiv ℝ (fun y ↦ fderiv ℝ (φ s) y (b k)) x (b k) := by
    have hΦ_s : ∀ᶠ s in 𝓝 t, (s, x) ∈ W :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds htx)
    filter_upwards [hΦ_s] with s hs
    have hcs : ContDiffAt ℝ 2 (φ s) x :=
      ((hφ.contDiffAt (hW.mem_nhds hs)).of_le (by norm_num)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    exact laplacian_eq_sum_fderiv_fderiv_apply b
      ((hcs.fderiv_right le_rfl).differentiableAt one_ne_zero)
  rw [hΔ_time]
  exact (HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_of_eventuallyEq hΔ_s

end FiniteDimHelpers

end SpaceTimeHelpers

end Papers.arxiv_2503_23516
