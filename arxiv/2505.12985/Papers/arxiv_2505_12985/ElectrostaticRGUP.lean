module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, "Stark
   Energy Shifts due to Quantum Gravity in RGUP Algebra", arXiv:2505.12985 (v1),
   https://arxiv.org/abs/2505.12985. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2505_12985.HydrogenRadial
public import Papers.arxiv_2505_12985.MinkowskiRGUP

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Electrostatic Lagrangian, RGUP Electric Field, and Modified Stark Hamiltonian

This module formalizes the introductory derivation of Section 3 (`\label{stark}`, lines 184–226)
of `GS_St.tex` (`arXiv:2505.12985v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Electrostatic Lagrangian and RGUP Electric Field (`GS_St.tex:198-216`)**:
   - `electrostaticLagrangian`, its partial-derivative sum identity on `E3`, the on-shell RGUP
     scaling factor `rgupDerivFactor` with $\mathcal{O}(\gamma^4)$ truncation match,
     `rgupElectrostaticLagrangian` and its $\mathcal{O}(\beta^2)$ match to Eq. (210),
     `rgupElectricField` (Eq. 214), and the minimal-length GUP operator `gupMinimalLengthField`
     recovered as $c \to \infty$.
2. **RGUP-Modified Hydrogen Hamiltonian, Stark Potential, and Errata (`GS_St.tex:187-224`)**:
   - `paperKineticEnergy` vs. `trueRelativisticKineticEnergy` (missing-$m^2$ erratum in $8mc^2$
     vs. $8m^3c^2$ and relativistic $\sqrt{1 + p^2/(m^2c^2)} - 1$ Taylor match),
   - `paperHamiltonianShift` (`\label{HR}`, Eq. 220), `paperStarkPerturbation` (`\label{V}`,
     Eq. 224), exact deformed substitutions `exactDeformedPaperHamiltonian` and
     `exactDeformedTrueHamiltonian`, and corrected perturbations `correctedLinearVrgup` and
     `correctedVrgup` with formal disproofs of the $(1 - 2\beta)$ vs. $(1 - 4\beta)$ erratum.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12985

open Asymptotics Filter InnerProductSpace Laplacian Topology
open scoped Gradient RealInnerProductSpace

/-! ### 1. Electrostatic Lagrangian and RGUP Electric Field -/

/-- Classical electrostatic Lagrangian density
$\mathcal{L}(x) = \frac{1}{2}\varepsilon_0 \lVert \nabla \phi(x) \rVert^2 - \rho(x)\phi(x)$. -/
def electrostaticLagrangian (ε₀ : ℝ) (φ ρ : E3 → ℝ) (x : E3) : ℝ :=
  (1 / 2 : ℝ) * ε₀ * ‖∇ φ x‖ ^ 2 - ρ x * φ x

theorem electrostaticLagrangian_def (ε₀ : ℝ) (φ ρ : E3 → ℝ) :
    electrostaticLagrangian ε₀ φ ρ =
      fun x : E3 ↦ (1 / 2 : ℝ) * ε₀ * ‖∇ φ x‖ ^ 2 - ρ x * φ x := by
  ext x; rw [electrostaticLagrangian]

@[simp]
theorem electrostaticLagrangian_apply (ε₀ : ℝ) (φ ρ : E3 → ℝ) (x : E3) :
    electrostaticLagrangian ε₀ φ ρ x = (2 : ℝ)⁻¹ * ε₀ * ‖∇ φ x‖ ^ 2 - ρ x * φ x := by
  rw [electrostaticLagrangian, one_div]

/-- Expressing `electrostaticLagrangian` via the electric field `E(x) = -∇ φ(x)`. -/
theorem electrostaticLagrangian_eq_electricField (ε₀ : ℝ) (φ ρ : E3 → ℝ) (x : E3) :
    (1 / 2 : ℝ) * ε₀ * ‖-∇ φ x‖ ^ 2 - ρ x * φ x = electrostaticLagrangian ε₀ φ ρ x := by
  simp [norm_neg]

/-- Equivalence between gradient-norm and partial-derivative sum forms on `E3` (Eq. 199). -/
theorem electrostaticLagrangian_eq_sum_partial (ε₀ : ℝ) (φ ρ : E3 → ℝ) (x : E3) :
    electrostaticLagrangian ε₀ φ ρ x =
      (1 / 2 : ℝ) * ε₀ * (∑ i : Fin 3, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) -
        ρ x * φ x := by
  rw [electrostaticLagrangian_apply, one_div]
  have hnorm : ‖∇ φ x‖ ^ 2 = ∑ i : Fin 3, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : fderiv ℝ φ x (EuclideanSpace.single i 1) = (∇ φ x) i := by
      rw [← inner_gradient_left (𝕜 := ℝ), EuclideanSpace.inner_single_right]
      simp
    rw [Real.norm_eq_abs, sq_abs, hcoord]
  rw [hnorm]

/-- On-shell RGUP derivative scaling factor $1 - \beta (mc)^2$ (`\label{2}`). -/
def rgupDerivFactor (β m c : ℝ) : ℝ :=
  1 - β * (m * c) ^ 2

theorem rgupDerivFactor_def : rgupDerivFactor = fun β m c : ℝ ↦ 1 - β * (m * c) ^ 2 := by
  funext β m c; rw [rgupDerivFactor]

@[simp]
theorem rgupDerivFactor_apply (β m c : ℝ) : rgupDerivFactor β m c = 1 - β * (m * c) ^ 2 := by
  rw [rgupDerivFactor]

/-- At $\beta = 0$, `rgupDerivFactor` equals $1$. -/
theorem rgupDerivFactor_zero (m c : ℝ) : rgupDerivFactor 0 m c = 1 := by simp

/-- Exact decomposition `1 + β * u = rgupDerivFactor β m c + β * (u + (m * c) ^ 2)`. -/
theorem rgupDerivFactor_onShell_truncation (β m c u : ℝ) :
    1 + β * u = rgupDerivFactor β m c + β * (u + (m * c) ^ 2) := by
  rw [rgupDerivFactor_apply]; ring

/-- With $\beta = \varepsilon \gamma^2$ and $u(\gamma) + (mc)^2 = \mathcal{O}(\gamma^2)$,
$1 + \beta u(\gamma)$ matches `rgupDerivFactor β m c` up to $\mathcal{O}(\gamma^4)$. -/
theorem rgupDerivFactor_onShell_isBigO (ε m c : ℝ) {u : ℝ → ℝ}
    (hu : (fun γ : ℝ ↦ u γ + (m * c) ^ 2) =O[𝓝 (0 : ℝ)] (fun γ ↦ γ ^ 2)) :
    (fun γ : ℝ ↦ (1 + (ε * γ ^ 2) * u γ) - rgupDerivFactor (ε * γ ^ 2) m c)
      =O[𝓝 (0 : ℝ)] (fun γ ↦ γ ^ 4) := by
  have heq : (fun γ : ℝ ↦ (1 + (ε * γ ^ 2) * u γ) - rgupDerivFactor (ε * γ ^ 2) m c) =
      fun γ : ℝ ↦ (ε * γ ^ 2) * (u γ + (m * c) ^ 2) := by
    ext γ; rw [rgupDerivFactor_onShell_truncation (ε * γ ^ 2) m c (u γ)]; ring
  rw [heq]
  have hpre : (fun γ : ℝ ↦ ε * γ ^ 2) =O[𝓝 (0 : ℝ)] (fun γ ↦ γ ^ 2) :=
    (isBigO_refl (fun γ : ℝ ↦ γ ^ 2) (𝓝 0)).const_mul_left ε
  exact (hpre.mul hu).congr' EventuallyEq.rfl (Eventually.of_forall fun γ ↦ by ring)

/-- Explicit $\mathcal{O}(\gamma^4)$ match for the second-order dispersion branch
$u(\gamma) = -(mc)^2 - 2\varepsilon\gamma^2(mc)^4 + r(\gamma)$ with
$r = \mathcal{O}(\gamma^4)$. -/
theorem rgupDerivFactor_onShell_expansion_isBigO (ε m c : ℝ) {u r : ℝ → ℝ}
    (hu : ∀ γ : ℝ, u γ = -(m * c) ^ 2 - 2 * ε * γ ^ 2 * (m * c) ^ 4 + r γ)
    (hr : r =O[𝓝 (0 : ℝ)] (fun γ ↦ γ ^ 4)) :
    (fun γ : ℝ ↦ (1 + (ε * γ ^ 2) * u γ) - rgupDerivFactor (ε * γ ^ 2) m c)
      =O[𝓝 (0 : ℝ)] (fun γ ↦ γ ^ 4) := by
  refine rgupDerivFactor_onShell_isBigO ε m c ?_
  have heq : (fun γ : ℝ ↦ u γ + (m * c) ^ 2) =
      fun γ : ℝ ↦ (-2 * ε * (m * c) ^ 4) * γ ^ 2 + r γ := by
    ext γ; rw [hu γ]; ring
  rw [heq]
  have h1 : (fun γ : ℝ ↦ (-2 * ε * (m * c) ^ 4) * γ ^ 2) =O[𝓝 (0 : ℝ)] (fun γ ↦ γ ^ 2) :=
    (isBigO_refl (fun γ : ℝ ↦ γ ^ 2) (𝓝 0)).const_mul_left _
  have h42 : (fun γ : ℝ ↦ γ ^ 4) =O[𝓝 (0 : ℝ)] (fun γ ↦ γ ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with γ hγ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hγ
    have hsq : γ ^ 2 ≤ 1 := by nlinarith [abs_nonneg γ, sq_abs γ]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow,
      show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) (by simpa [sq_abs] using hsq)
  exact h1.add (hr.trans h42)

/-- Connecting `dispersionRoot` to `rgupDerivFactor` (`GS_St.tex:161, 206`):
`1 + (ε * γ^2) * dispersionRoot (ε * γ^2) m c` matches `rgupDerivFactor (ε * γ^2) m c` up to
$\mathcal{O}(\gamma^4)$ as $\gamma \to 0$. -/
theorem rgupDerivFactor_onShell_dispersionRoot_isBigO (ε m c : ℝ) :
    (fun γ : ℝ ↦ (1 + (ε * γ ^ 2) * dispersionRoot (ε * γ ^ 2) m c) -
        rgupDerivFactor (ε * γ ^ 2) m c)
      =O[𝓝 (0 : ℝ)] (fun γ ↦ γ ^ 4) := by
  let r : ℝ → ℝ := fun γ ↦ dispersionRoot (ε * γ ^ 2) m c -
    (-(m * c) ^ 2 - 2 * ε * γ ^ 2 * (m * c) ^ 4)
  refine rgupDerivFactor_onShell_expansion_isBigO ε m c
    (u := fun γ ↦ dispersionRoot (ε * γ ^ 2) m c) (r := r) (fun γ ↦ by dsimp [r]; ring) ?_
  refine IsBigO.of_bound (32 * ε ^ 2 * (m * c) ^ 6) ?_
  have hc : ContinuousAt (fun γ : ℝ ↦ 8 * |ε| * γ ^ 2 * (m * c) ^ 2) 0 := by fun_prop
  have hev : ∀ᶠ γ : ℝ in 𝓝 (0 : ℝ), 8 * |ε| * γ ^ 2 * (m * c) ^ 2 < 3 / 4 :=
    hc.eventually (Iio_mem_nhds (by norm_num : (8 * |ε| * (0 : ℝ) ^ 2 * (m * c) ^ 2 : ℝ) < 3 / 4))
  filter_upwards [hev] with γ hγ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ γ ^ 4)]
  exact dispersionRoot_asymptotic_bound hγ.le

/-- RGUP-modified electrostatic Lagrangian density (`\label{3}`). -/
def rgupElectrostaticLagrangian (ε₀ β m c : ℝ) (φ ρ : E3 → ℝ) (x : E3) : ℝ :=
  (1 / 2 : ℝ) * ε₀ * ‖rgupDerivFactor β m c • ∇ φ x‖ ^ 2 - ρ x * φ x

theorem rgupElectrostaticLagrangian_def (ε₀ β m c : ℝ) (φ ρ : E3 → ℝ) :
    rgupElectrostaticLagrangian ε₀ β m c φ ρ =
      fun x : E3 ↦ (1 / 2 : ℝ) * ε₀ * ‖rgupDerivFactor β m c • ∇ φ x‖ ^ 2 - ρ x * φ x := by
  ext x; rw [rgupElectrostaticLagrangian]

@[simp]
theorem rgupElectrostaticLagrangian_apply (ε₀ β m c : ℝ) (φ ρ : E3 → ℝ) (x : E3) :
    rgupElectrostaticLagrangian ε₀ β m c φ ρ x =
      (2 : ℝ)⁻¹ * ε₀ * (|1 - β * (m * c) ^ 2| * ‖∇ φ x‖) ^ 2 - ρ x * φ x := by
  rw [rgupElectrostaticLagrangian, one_div, norm_smul, Real.norm_eq_abs, rgupDerivFactor_apply]

/-- Scaling $\phi$ by `rgupDerivFactor β m c` scales $\nabla \phi$ by the same factor. -/
theorem gradient_rgupDerivFactor_smul (β m c : ℝ) (φ : E3 → ℝ) (x : E3) :
    ∇ (rgupDerivFactor β m c • φ) x = rgupDerivFactor β m c • ∇ φ x := by
  simpa using TauCeti.gradient_const_smul (f := φ) (x := x) (rgupDerivFactor β m c)

/-- Exact expansion of `rgupElectrostaticLagrangian` isolating Eq. (210) and the
$\mathcal{O}(\beta^2)$ remainder. -/
theorem rgupElectrostaticLagrangian_expansion (ε₀ β m c : ℝ) (φ ρ : E3 → ℝ) (x : E3) :
    rgupElectrostaticLagrangian ε₀ β m c φ ρ x =
      (1 / 2 : ℝ) * ε₀ * (1 - 2 * β * (m * c) ^ 2) * ‖∇ φ x‖ ^ 2 - ρ x * φ x +
        (1 / 2 : ℝ) * ε₀ * β ^ 2 * (m * c) ^ 4 * ‖∇ φ x‖ ^ 2 := by
  rw [rgupElectrostaticLagrangian_apply, mul_pow, sq_abs]; ring

/-- Eq. (210) agrees with `rgupElectrostaticLagrangian` up to $\mathcal{O}(\beta^2)$ as
$\beta \to 0$. -/
theorem isBigO_rgupElectrostaticLagrangian_sub_paper (ε₀ m c : ℝ) (φ ρ : E3 → ℝ) (x : E3) :
    (fun β : ℝ ↦ rgupElectrostaticLagrangian ε₀ β m c φ ρ x -
        ((1 / 2 : ℝ) * ε₀ * (1 - 2 * β * (m * c) ^ 2) * ‖∇ φ x‖ ^ 2 - ρ x * φ x))
      =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2) := by
  have heq : (fun β : ℝ ↦ rgupElectrostaticLagrangian ε₀ β m c φ ρ x -
      ((1 / 2 : ℝ) * ε₀ * (1 - 2 * β * (m * c) ^ 2) * ‖∇ φ x‖ ^ 2 - ρ x * φ x)) =
      fun β : ℝ ↦ ((1 / 2 : ℝ) * ε₀ * (m * c) ^ 4 * ‖∇ φ x‖ ^ 2) * β ^ 2 := by
    ext β; rw [rgupElectrostaticLagrangian_expansion]; ring
  rw [heq]
  exact (isBigO_refl (fun β : ℝ ↦ β ^ 2) (𝓝 0)).const_mul_left _

/-- At $\beta = 0$, `rgupElectrostaticLagrangian` reduces to `electrostaticLagrangian`. -/
theorem rgupElectrostaticLagrangian_zero (ε₀ m c : ℝ) (φ ρ : E3 → ℝ) (x : E3) :
    rgupElectrostaticLagrangian ε₀ 0 m c φ ρ x = electrostaticLagrangian ε₀ φ ρ x := by simp

/-- RGUP-modified electric field $E(x)_{\mathrm{RGUP}} = (1 - \beta (mc)^2) E(x)$ (Eq. 214). -/
def rgupElectricField (β m c : ℝ) (E : E3 → E3) (x : E3) : E3 :=
  rgupDerivFactor β m c • E x

theorem rgupElectricField_def (β m c : ℝ) (E : E3 → E3) :
    rgupElectricField β m c E = fun x : E3 ↦ rgupDerivFactor β m c • E x := by
  ext x; rw [rgupElectricField]

@[simp]
theorem rgupElectricField_apply (β m c : ℝ) (E : E3 → E3) (x : E3) :
    rgupElectricField β m c E x = (1 - β * (m * c) ^ 2) • E x := by
  rw [rgupElectricField, rgupDerivFactor_apply]

/-- At $\beta = 0$, `rgupElectricField` equals `E x`. -/
theorem rgupElectricField_zero (m c : ℝ) (E : E3 → E3) (x : E3) :
    rgupElectricField 0 m c E x = E x := by simp

/-- Substituting `E x = -∇ φ x` into `rgupElectricField` recovers the energy density of
`rgupElectrostaticLagrangian`. -/
theorem rgupElectricField_of_neg_gradient (ε₀ β m c : ℝ) (φ ρ : E3 → ℝ) {E : E3 → E3} {x : E3}
    (hE : E x = -∇ φ x) :
    rgupElectricField β m c E x = -(rgupDerivFactor β m c • ∇ φ x) ∧
      (1 / 2 : ℝ) * ε₀ * ‖rgupElectricField β m c E x‖ ^ 2 - ρ x * φ x =
        rgupElectrostaticLagrangian ε₀ β m c φ ρ x := by
  refine ⟨?_, ?_⟩
  · rw [rgupElectricField, hE, smul_neg]
  · rw [rgupElectricField, hE, norm_smul, norm_neg, Real.norm_eq_abs,
      rgupElectrostaticLagrangian_apply, rgupDerivFactor_apply, one_div]

/-- Non-relativistic minimal-length GUP electric-field operator
$(1 - \beta \hbar^2 \Delta) \vec{E}(x)$ (`GS_St.tex:216`). -/
def gupMinimalLengthField (β ħ : ℝ) (E : E3 → E3) (x : E3) : E3 :=
  E x - (β * ħ ^ 2) • Δ E x

theorem gupMinimalLengthField_def (β ħ : ℝ) (E : E3 → E3) :
    gupMinimalLengthField β ħ E = fun x : E3 ↦ E x - (β * ħ ^ 2) • Δ E x := by
  ext x; rw [gupMinimalLengthField]

@[simp]
theorem gupMinimalLengthField_apply (β ħ : ℝ) (E : E3 → E3) (x : E3) :
    gupMinimalLengthField β ħ E x = E x - (β * ħ ^ 2) • Δ E x := by
  rw [gupMinimalLengthField]

/-- The minimal-length GUP electric-field operator differs from `E x` by `-β * ħ ^ 2 • Δ E x`. -/
theorem gupMinimalLengthField_sub_self (β ħ : ℝ) (E : E3 → E3) (x : E3) :
    gupMinimalLengthField β ħ E x - E x = (-β * ħ ^ 2) • Δ E x := by
  rw [gupMinimalLengthField_apply, sub_sub_cancel_left, ← neg_smul]; congr 1; ring

/-- When `E = -∇ φ`, `gupMinimalLengthField` equals `-(∇ φ x - (β * ħ ^ 2) • Δ (∇ φ) x)`. -/
theorem gupMinimalLengthField_neg_gradient (β ħ : ℝ) (φ : E3 → ℝ) (x : E3) :
    gupMinimalLengthField β ħ (fun y ↦ -∇ φ y) x = -(∇ φ x - (β * ħ ^ 2) • Δ (∇ φ) x) := by
  have hneg : (fun y ↦ -∇ φ y) = -(∇ φ) := rfl
  rw [gupMinimalLengthField_apply, hneg, laplacian_neg, Pi.neg_apply, smul_neg, sub_neg_eq_add]
  abel

/-- Non-relativistic limit $c \to \infty$ of `(1 - β * (energy / c) ^ 2) • E x - (β * ħ ^ 2) •
Δ E x` recovering `gupMinimalLengthField β ħ E x`. -/
theorem tendsto_relGupField_atTop (β ħ energy : ℝ) (E : E3 → E3) (x : E3) :
    Tendsto (fun c : ℝ ↦ (1 - β * (energy / c) ^ 2) • E x - (β * ħ ^ 2) • Δ E x)
      atTop (𝓝 (gupMinimalLengthField β ħ E x)) := by
  have hdiv : Tendsto (fun c : ℝ ↦ energy / c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcoeff : Tendsto (fun c : ℝ ↦ 1 - β * (energy / c) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (hdiv.pow 2))
  have hsmul : Tendsto (fun c : ℝ ↦ (1 - β * (energy / c) ^ 2) • E x) atTop (𝓝 ((1 : ℝ) • E x)) :=
    hcoeff.smul tendsto_const_nhds
  simpa [gupMinimalLengthField_apply, one_smul] using hsmul.sub tendsto_const_nhds

/-! ### 2. RGUP-Modified Hydrogen Hamiltonian, Stark Potential, and Errata -/

/-- Unperturbed relativistic kinetic energy as written in Eq. (187) (`\label{H}`). -/
def paperKineticEnergy (m c p2 p4 : ℝ) : ℝ :=
  p2 / (2 * m) - p4 / (8 * m * c ^ 2)

theorem paperKineticEnergy_def :
    paperKineticEnergy = fun m c p2 p4 : ℝ ↦ p2 / (2 * m) - p4 / (8 * m * c ^ 2) := by
  funext m c p2 p4; rw [paperKineticEnergy]

@[simp]
theorem paperKineticEnergy_apply (m c p2 p4 : ℝ) :
    paperKineticEnergy m c p2 p4 = p2 / (2 * m) - p4 / (8 * m * c ^ 2) := by
  rw [paperKineticEnergy]

/-- True relativistic kinetic energy to fourth order in momentum,
$p^2 / (2m) - p^4 / (8 m^3 c^2)$. -/
def trueRelativisticKineticEnergy (m c p2 p4 : ℝ) : ℝ :=
  p2 / (2 * m) - p4 / (8 * m ^ 3 * c ^ 2)

theorem trueRelativisticKineticEnergy_def :
    trueRelativisticKineticEnergy =
      fun m c p2 p4 : ℝ ↦ p2 / (2 * m) - p4 / (8 * m ^ 3 * c ^ 2) := by
  funext m c p2 p4; rw [trueRelativisticKineticEnergy]

@[simp]
theorem trueRelativisticKineticEnergy_apply (m c p2 p4 : ℝ) :
    trueRelativisticKineticEnergy m c p2 p4 = p2 / (2 * m) - p4 / (8 * m ^ 3 * c ^ 2) := by
  rw [trueRelativisticKineticEnergy]

/-- Exact relativistic energy $\sqrt{p^2 c^2 + m^2 c^4} - m c^2$ matches
`trueRelativisticKineticEnergy m c p2 (p2 ^ 2)` up to $\mathcal{O}(p^6 / (m^5 c^4))$. -/
theorem trueRelativisticKineticEnergy_dispersion_match {m c p2 : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hp : 0 ≤ p2) (hsmall : p2 ≤ 4 * m ^ 2 * c ^ 2) :
    m * c ^ 2 * (Real.sqrt (1 + p2 / (m ^ 2 * c ^ 2)) - 1) -
        trueRelativisticKineticEnergy m c p2 (p2 ^ 2) =
      m * c ^ 2 * ((p2 / (m ^ 2 * c ^ 2)) ^ 3 / 8 - (p2 / (m ^ 2 * c ^ 2)) ^ 4 / 64) /
        (Real.sqrt (1 + p2 / (m ^ 2 * c ^ 2)) +
          (1 + (p2 / (m ^ 2 * c ^ 2)) / 2 - (p2 / (m ^ 2 * c ^ 2)) ^ 2 / 8)) := by
  set t := p2 / (m ^ 2 * c ^ 2)
  have hden : 0 < m ^ 2 * c ^ 2 := by positivity
  have ht0 : 0 ≤ t := div_nonneg hp hden.le
  have ht4 : t ≤ 4 := (div_le_iff₀ hden).mpr (by linarith)
  have hquad : 0 < 1 + t / 2 - t ^ 2 / 8 := by nlinarith [ht0, ht4]
  have hsum_ne : Real.sqrt (1 + t) + (1 + t / 2 - t ^ 2 / 8) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hquad).ne'
  have hid : Real.sqrt (1 + t) - (1 + t / 2 - t ^ 2 / 8) =
      (t ^ 3 / 8 - t ^ 4 / 64) / (Real.sqrt (1 + t) + (1 + t / 2 - t ^ 2 / 8)) := by
    rw [eq_div_iff hsum_ne]
    have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
    calc (Real.sqrt (1 + t) - (1 + t / 2 - t ^ 2 / 8)) *
            (Real.sqrt (1 + t) + (1 + t / 2 - t ^ 2 / 8))
        = Real.sqrt (1 + t) ^ 2 - (1 + t / 2 - t ^ 2 / 8) ^ 2 := by ring
      _ = (1 + t) - (1 + t / 2 - t ^ 2 / 8) ^ 2 := by rw [hsq]
      _ = t ^ 3 / 8 - t ^ 4 / 64 := by ring
  have htk : m * c ^ 2 * (t / 2 - t ^ 2 / 8) = trueRelativisticKineticEnergy m c p2 (p2 ^ 2) := by
    rw [trueRelativisticKineticEnergy_apply]; dsimp [t]; field_simp [hm.ne', hc.ne']
  calc m * c ^ 2 * (Real.sqrt (1 + t) - 1) - trueRelativisticKineticEnergy m c p2 (p2 ^ 2)
      = m * c ^ 2 * (Real.sqrt (1 + t) - (1 + t / 2 - t ^ 2 / 8)) := by rw [← htk]; ring
    _ = m * c ^ 2 * ((t ^ 3 / 8 - t ^ 4 / 64) /
          (Real.sqrt (1 + t) + (1 + t / 2 - t ^ 2 / 8))) := by rw [hid]
    _ = _ := by ring

/-- Exact difference between `paperKineticEnergy` (missing $m^2$) and
`trueRelativisticKineticEnergy`. -/
theorem paperKineticEnergy_sub_trueRelativistic {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (p2 p4 : ℝ) :
    paperKineticEnergy m c p2 p4 - trueRelativisticKineticEnergy m c p2 p4 =
      -p4 * (m ^ 2 - 1) / (8 * m ^ 3 * c ^ 2) := by
  rw [paperKineticEnergy_apply, trueRelativisticKineticEnergy_apply]; field_simp [hm, hc]; ring

/-- Erratum (Eq. 187): `paperKineticEnergy` differs from `trueRelativisticKineticEnergy`
whenever $p^4 \neq 0, m \neq 0, m^2 \neq 1, c \neq 0$. -/
theorem paperKineticEnergy_ne_trueRelativistic {m c p2 p4 : ℝ} (hp4 : p4 ≠ 0) (hm : m ≠ 0)
    (hm2 : m ^ 2 ≠ 1) (hc : c ≠ 0) :
    paperKineticEnergy m c p2 p4 ≠ trueRelativisticKineticEnergy m c p2 p4 := by
  intro h
  have hsub := sub_eq_zero.mpr h
  rw [paperKineticEnergy_sub_trueRelativistic hm hc] at hsub
  exact absurd (div_eq_zero_iff.mp hsub) (not_or.mpr
    ⟨mul_ne_zero (neg_ne_zero.mpr hp4) (sub_ne_zero.mpr hm2),
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hm)) (pow_ne_zero 2 hc)⟩)

/-- Concrete witness of the missing-$m^2$ erratum in Eq. (187) at $m = 2, c = 1, p^2 = 1,
p^4 = 1$. -/
theorem paperKineticEnergy_ne_trueRelativistic_witness :
    paperKineticEnergy 2 1 1 1 ≠ trueRelativisticKineticEnergy 2 1 1 1 :=
  paperKineticEnergy_ne_trueRelativistic one_ne_zero (by norm_num) (by norm_num) one_ne_zero

/-- Uniform $z$-field potential $\phi(x) = -E_{\mathrm{mag}} x_2$ gives `-∇ φ x = E_mag • e₂`
and dipole Stark interaction `-e * E_mag * x 2 * (1 - β * (m * c) ^ 2)`. -/
theorem uniformZField_rgupDipole (β m c e E_mag : ℝ) (x : E3) :
    -∇ (fun y : E3 ↦ -E_mag * y 2) x = E_mag • EuclideanSpace.single (2 : Fin 3) 1 ∧
      -e * ⟪rgupElectricField β m c (fun y : E3 ↦ -∇ (fun w : E3 ↦ -E_mag * w 2) y) x, x⟫_ℝ =
        -e * E_mag * x 2 * (1 - β * (m * c) ^ 2) := by
  have hgrad : ∀ y : E3, -∇ (fun w : E3 ↦ -E_mag * w 2) y =
      E_mag • EuclideanSpace.single (2 : Fin 3) 1 := fun y ↦ by
    have hga : HasGradientAt (fun w : E3 ↦ -E_mag * w 2)
        ((-E_mag) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) y := by
      refine hasGradientAt_iff_hasFDerivAt.mpr ?_
      have heq : (fun w : E3 ↦ -E_mag * w 2) =
          fun w : E3 ↦ ((-E_mag) • (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ)) w := by
        ext w; simp
      have hdual : toDual ℝ E3 ((-E_mag) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
          (-E_mag) • (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ) := by
        ext w; simp [EuclideanSpace.inner_single_left]
      rw [heq, hdual]
      exact ContinuousLinearMap.hasFDerivAt _
    rw [hga.gradient, neg_smul, neg_neg]
  refine ⟨hgrad x, ?_⟩
  rw [rgupElectricField_apply, hgrad x, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp only [starRingEnd_apply, star_one, one_mul]
  ring

/-- Paper Eq. (220) (`\label{HR}`) RGUP-modified hydrogen Hamiltonian. -/
def paperHamiltonianShift (β m c e E_mag p2 p4 z U : ℝ) : ℝ :=
  (1 - 2 * β * (m * c) ^ 2) * (p2 / (2 * m) - p4 / (8 * m * c ^ 2)) -
    e * (1 - β * (m * c) ^ 2) * E_mag * z + U

theorem paperHamiltonianShift_def :
    paperHamiltonianShift = fun β m c e E_mag p2 p4 z U : ℝ ↦
      (1 - 2 * β * (m * c) ^ 2) * (p2 / (2 * m) - p4 / (8 * m * c ^ 2)) -
        e * (1 - β * (m * c) ^ 2) * E_mag * z + U := by
  funext β m c e E_mag p2 p4 z U; rw [paperHamiltonianShift]

@[simp]
theorem paperHamiltonianShift_apply (β m c e E_mag p2 p4 z U : ℝ) :
    paperHamiltonianShift β m c e E_mag p2 p4 z U =
      (1 - 2 * β * (m * c) ^ 2) * (p2 / (2 * m) - p4 / (8 * m * c ^ 2)) -
        e * (1 - β * (m * c) ^ 2) * E_mag * z + U := by
  rw [paperHamiltonianShift]

/-- Paper Eq. (224) (`\label{V}`) RGUP-modified Stark perturbation potential. -/
def paperStarkPerturbation (β m c e E_mag p2 p4 z : ℝ) : ℝ :=
  -2 * β * (m * c) ^ 2 * (p2 / (2 * m) - p4 / (8 * m * c ^ 2)) -
    e * E_mag * z * (1 - β * (m * c) ^ 2)

theorem paperStarkPerturbation_def :
    paperStarkPerturbation = fun β m c e E_mag p2 p4 z : ℝ ↦
      -2 * β * (m * c) ^ 2 * (p2 / (2 * m) - p4 / (8 * m * c ^ 2)) -
        e * E_mag * z * (1 - β * (m * c) ^ 2) := by
  funext β m c e E_mag p2 p4 z; rw [paperStarkPerturbation]

@[simp]
theorem paperStarkPerturbation_apply (β m c e E_mag p2 p4 z : ℝ) :
    paperStarkPerturbation β m c e E_mag p2 p4 z =
      -(2 * β * (m * c) ^ 2 * (p2 / (2 * m) - p4 / (8 * m * c ^ 2))) -
        e * E_mag * z * (1 - β * (m * c) ^ 2) := by
  rw [paperStarkPerturbation, neg_mul, neg_mul, neg_mul]

/-- Eq. (220) decomposes as unperturbed `paperKineticEnergy + U` plus `paperStarkPerturbation`. -/
theorem paperHamiltonianShift_eq_add_paperStarkPerturbation (β m c e E_mag p2 p4 z U : ℝ) :
    paperHamiltonianShift β m c e E_mag p2 p4 z U =
      (paperKineticEnergy m c p2 p4 + U) + paperStarkPerturbation β m c e E_mag p2 p4 z := by
  simp only [paperHamiltonianShift_apply, paperKineticEnergy_apply, paperStarkPerturbation_apply]
  ring

/-- At $\beta = 0$, Eq. (224) recovers the standard Stark interaction $-e E_{\mathrm{mag}} z$. -/
theorem paperStarkPerturbation_zero (m c e E_mag p2 p4 z : ℝ) :
    paperStarkPerturbation 0 m c e E_mag p2 p4 z = -e * E_mag * z := by
  simp only [paperStarkPerturbation_apply]; ring

/-- Exact deformed Hamiltonian obtained from $p \mapsto (1 - \beta(mc)^2) p_0$ and
$|\vec{E}| \mapsto (1 - \beta(mc)^2) |\vec{E}|$ in `paperKineticEnergy + U`. -/
def exactDeformedPaperHamiltonian (β m c e E_mag p2 p4 z U : ℝ) : ℝ :=
  paperKineticEnergy m c (rgupDerivFactor β m c ^ 2 * p2) (rgupDerivFactor β m c ^ 4 * p4) -
    e * (rgupDerivFactor β m c * E_mag) * z + U

theorem exactDeformedPaperHamiltonian_def :
    exactDeformedPaperHamiltonian = fun β m c e E_mag p2 p4 z U : ℝ ↦
      ((1 - β * (m * c) ^ 2) ^ 2 * p2) / (2 * m) -
        ((1 - β * (m * c) ^ 2) ^ 4 * p4) / (8 * m * c ^ 2) -
        e * ((1 - β * (m * c) ^ 2) * E_mag) * z + U := by
  funext β m c e E_mag p2 p4 z U; simp [exactDeformedPaperHamiltonian]

@[simp]
theorem exactDeformedPaperHamiltonian_apply (β m c e E_mag p2 p4 z U : ℝ) :
    exactDeformedPaperHamiltonian β m c e E_mag p2 p4 z U =
      ((1 - β * (m * c) ^ 2) ^ 2 * p2) / (2 * m) -
        ((1 - β * (m * c) ^ 2) ^ 4 * p4) / (8 * m * c ^ 2) -
        e * ((1 - β * (m * c) ^ 2) * E_mag) * z + U := by
  simp [exactDeformedPaperHamiltonian]

/-- Exact deformed Hamiltonian obtained from $p \mapsto (1 - \beta(mc)^2) p_0$ and
$|\vec{E}| \mapsto (1 - \beta(mc)^2) |\vec{E}|$ in `trueRelativisticKineticEnergy + U`. -/
def exactDeformedTrueHamiltonian (β m c e E_mag p2 p4 z U : ℝ) : ℝ :=
  trueRelativisticKineticEnergy m c (rgupDerivFactor β m c ^ 2 * p2)
      (rgupDerivFactor β m c ^ 4 * p4) -
    e * (rgupDerivFactor β m c * E_mag) * z + U

theorem exactDeformedTrueHamiltonian_def :
    exactDeformedTrueHamiltonian = fun β m c e E_mag p2 p4 z U : ℝ ↦
      ((1 - β * (m * c) ^ 2) ^ 2 * p2) / (2 * m) -
        ((1 - β * (m * c) ^ 2) ^ 4 * p4) / (8 * m ^ 3 * c ^ 2) -
        e * ((1 - β * (m * c) ^ 2) * E_mag) * z + U := by
  funext β m c e E_mag p2 p4 z U; simp [exactDeformedTrueHamiltonian]

@[simp]
theorem exactDeformedTrueHamiltonian_apply (β m c e E_mag p2 p4 z U : ℝ) :
    exactDeformedTrueHamiltonian β m c e E_mag p2 p4 z U =
      ((1 - β * (m * c) ^ 2) ^ 2 * p2) / (2 * m) -
        ((1 - β * (m * c) ^ 2) ^ 4 * p4) / (8 * m ^ 3 * c ^ 2) -
        e * ((1 - β * (m * c) ^ 2) * E_mag) * z + U := by
  simp [exactDeformedTrueHamiltonian]

/-- Exact linear-in-$\beta$ RGUP perturbation on the paper's kinetic symbol ($8 m c^2$), fixing
the $(1 - 2\beta)$ vs. $(1 - 4\beta)$ binomial coefficient on $p^4$. -/
def correctedLinearVrgup (β m c e E_mag p2 p4 z : ℝ) : ℝ :=
  -2 * β * (m * c) ^ 2 * (p2 / (2 * m)) + 4 * β * (m * c) ^ 2 * (p4 / (8 * m * c ^ 2)) -
    e * E_mag * z * (1 - β * (m * c) ^ 2)

theorem correctedLinearVrgup_def :
    correctedLinearVrgup = fun β m c e E_mag p2 p4 z : ℝ ↦
      -2 * β * (m * c) ^ 2 * (p2 / (2 * m)) + 4 * β * (m * c) ^ 2 * (p4 / (8 * m * c ^ 2)) -
        e * E_mag * z * (1 - β * (m * c) ^ 2) := by
  funext β m c e E_mag p2 p4 z; rw [correctedLinearVrgup]

@[simp]
theorem correctedLinearVrgup_apply (β m c e E_mag p2 p4 z : ℝ) :
    correctedLinearVrgup β m c e E_mag p2 p4 z =
      -(2 * β * (m * c) ^ 2 * (p2 / (2 * m))) + 4 * β * (m * c) ^ 2 * (p4 / (8 * m * c ^ 2)) -
        e * E_mag * z * (1 - β * (m * c) ^ 2) := by
  rw [correctedLinearVrgup, neg_mul, neg_mul, neg_mul]

/-- Fully corrected first-order RGUP Stark perturbation, incorporating both $(1 - 4\beta)$ on
$p^4$ and the true relativistic denominator $8 m^3 c^2$. -/
def correctedVrgup (β m c e E_mag p2 p4 z : ℝ) : ℝ :=
  -2 * β * (m * c) ^ 2 * (p2 / (2 * m)) + 4 * β * (m * c) ^ 2 * (p4 / (8 * m ^ 3 * c ^ 2)) -
    e * E_mag * z * (1 - β * (m * c) ^ 2)

theorem correctedVrgup_def :
    correctedVrgup = fun β m c e E_mag p2 p4 z : ℝ ↦
      -2 * β * (m * c) ^ 2 * (p2 / (2 * m)) + 4 * β * (m * c) ^ 2 * (p4 / (8 * m ^ 3 * c ^ 2)) -
        e * E_mag * z * (1 - β * (m * c) ^ 2) := by
  funext β m c e E_mag p2 p4 z; rw [correctedVrgup]

@[simp]
theorem correctedVrgup_apply (β m c e E_mag p2 p4 z : ℝ) :
    correctedVrgup β m c e E_mag p2 p4 z =
      -(2 * β * (m * c) ^ 2 * (p2 / (2 * m))) +
          4 * β * (m * c) ^ 2 * (p4 / (8 * m ^ 3 * c ^ 2)) -
        e * E_mag * z * (1 - β * (m * c) ^ 2) := by
  rw [correctedVrgup, neg_mul, neg_mul, neg_mul]

/-- At $\beta = 0$, both `correctedLinearVrgup` and `correctedVrgup` equal `-e * E_mag * z`. -/
theorem correctedVrgup_zero (m c e E_mag p2 p4 z : ℝ) :
    correctedLinearVrgup 0 m c e E_mag p2 p4 z = -e * E_mag * z ∧
      correctedVrgup 0 m c e E_mag p2 p4 z = -e * E_mag * z := by
  simp only [correctedLinearVrgup_apply, correctedVrgup_apply]; constructor <;> ring

/-- Exact polynomial identity isolating `correctedLinearVrgup` plus $\mathcal{O}(\beta^2)$ terms
in `exactDeformedPaperHamiltonian - (paperKineticEnergy + U)`. -/
theorem exactDeformedPaperHamiltonian_sub_unperturbed (β m c e E_mag p2 p4 z U : ℝ) :
    exactDeformedPaperHamiltonian β m c e E_mag p2 p4 z U - (paperKineticEnergy m c p2 p4 + U) =
      correctedLinearVrgup β m c e E_mag p2 p4 z +
        β ^ 2 * ((m * c) ^ 4 * (p2 / (2 * m)) -
          (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
            (p4 / (8 * m * c ^ 2))) := by
  simp only [exactDeformedPaperHamiltonian_apply, paperKineticEnergy_apply,
    correctedLinearVrgup_apply]; ring

/-- `correctedLinearVrgup` matches the exact deformed shift of `paperKineticEnergy + U` up to
$\mathcal{O}(\beta^2)$ as $\beta \to 0$. -/
theorem isBigO_exactDeformedPaper_sub_correctedLinearVrgup (m c e E_mag p2 p4 z U : ℝ) :
    (fun β : ℝ ↦ (exactDeformedPaperHamiltonian β m c e E_mag p2 p4 z U -
        (paperKineticEnergy m c p2 p4 + U)) - correctedLinearVrgup β m c e E_mag p2 p4 z)
      =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2) := by
  have heq : (fun β : ℝ ↦ (exactDeformedPaperHamiltonian β m c e E_mag p2 p4 z U -
      (paperKineticEnergy m c p2 p4 + U)) - correctedLinearVrgup β m c e E_mag p2 p4 z) =
      fun β : ℝ ↦ ((m * c) ^ 4 * (p2 / (2 * m)) -
        (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
          (p4 / (8 * m * c ^ 2))) * β ^ 2 := by
    ext β; rw [exactDeformedPaperHamiltonian_sub_unperturbed]; ring
  rw [heq]
  have hbdd : (fun β : ℝ ↦ (m * c) ^ 4 * (p2 / (2 * m)) -
      (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
        (p4 / (8 * m * c ^ 2))) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ContinuousAt.isBigO (by fun_prop)
  simpa using hbdd.mul (isBigO_refl (fun β : ℝ ↦ β ^ 2) (𝓝 0))

/-- Exact polynomial identity isolating `correctedVrgup` plus $\mathcal{O}(\beta^2)$ terms in
`exactDeformedTrueHamiltonian - (trueRelativisticKineticEnergy + U)`. -/
theorem exactDeformedTrueHamiltonian_sub_unperturbed (β m c e E_mag p2 p4 z U : ℝ) :
    exactDeformedTrueHamiltonian β m c e E_mag p2 p4 z U -
        (trueRelativisticKineticEnergy m c p2 p4 + U) =
      correctedVrgup β m c e E_mag p2 p4 z +
        β ^ 2 * ((m * c) ^ 4 * (p2 / (2 * m)) -
          (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
            (p4 / (8 * m ^ 3 * c ^ 2))) := by
  simp only [exactDeformedTrueHamiltonian_apply, trueRelativisticKineticEnergy_apply,
    correctedVrgup_apply]; ring

/-- `correctedVrgup` matches the exact deformed shift of `trueRelativisticKineticEnergy + U` up
to $\mathcal{O}(\beta^2)$ as $\beta \to 0$. -/
theorem isBigO_exactDeformedTrue_sub_correctedVrgup (m c e E_mag p2 p4 z U : ℝ) :
    (fun β : ℝ ↦ (exactDeformedTrueHamiltonian β m c e E_mag p2 p4 z U -
        (trueRelativisticKineticEnergy m c p2 p4 + U)) - correctedVrgup β m c e E_mag p2 p4 z)
      =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2) := by
  have heq : (fun β : ℝ ↦ (exactDeformedTrueHamiltonian β m c e E_mag p2 p4 z U -
      (trueRelativisticKineticEnergy m c p2 p4 + U)) - correctedVrgup β m c e E_mag p2 p4 z) =
      fun β : ℝ ↦ ((m * c) ^ 4 * (p2 / (2 * m)) -
        (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
          (p4 / (8 * m ^ 3 * c ^ 2))) * β ^ 2 := by
    ext β; rw [exactDeformedTrueHamiltonian_sub_unperturbed]; ring
  rw [heq]
  have hbdd : (fun β : ℝ ↦ (m * c) ^ 4 * (p2 / (2 * m)) -
      (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
        (p4 / (8 * m ^ 3 * c ^ 2))) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ContinuousAt.isBigO (by fun_prop)
  simpa using hbdd.mul (isBigO_refl (fun β : ℝ ↦ β ^ 2) (𝓝 0))

/-- Exact discrepancy `-β * m * p4 / 4` between Eq. (224) and `correctedLinearVrgup`. -/
theorem paperStarkPerturbation_sub_correctedLinearVrgup (β : ℝ) {m c : ℝ} (hm : m ≠ 0)
    (hc : c ≠ 0) (e E_mag p2 p4 z : ℝ) :
    paperStarkPerturbation β m c e E_mag p2 p4 z - correctedLinearVrgup β m c e E_mag p2 p4 z =
      -β * m * p4 / 4 := by
  simp only [paperStarkPerturbation_apply, correctedLinearVrgup_apply]
  have hm2 : 8 * m * c ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hm) (pow_ne_zero 2 hc)
  field_simp [hm2]; ring

/-- Erratum (Eq. 220/224): `paperStarkPerturbation` differs from `correctedLinearVrgup` whenever
$\beta \neq 0, m \neq 0, c \neq 0, p^4 \neq 0$. -/
theorem paperStarkPerturbation_ne_correctedLinearVrgup {β m c p4 : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0)
    (hc : c ≠ 0) (hp4 : p4 ≠ 0) (e E_mag p2 z : ℝ) :
    paperStarkPerturbation β m c e E_mag p2 p4 z ≠
      correctedLinearVrgup β m c e E_mag p2 p4 z := by
  intro h
  have hsub := sub_eq_zero.mpr h
  rw [paperStarkPerturbation_sub_correctedLinearVrgup β hm hc] at hsub
  have hnum : -β * m * p4 ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβ) hm) hp4
  exact absurd (div_eq_zero_iff.mp hsub) (not_or.mpr ⟨hnum, by norm_num⟩)

/-- Asymptotic disproof of Eq. (220)/(224): `paperStarkPerturbation` fails to match the true
deformed shift even to order $o(\beta)$ as $\beta \to 0$ whenever $m \neq 0, c \neq 0, p^4 \neq 0$.
-/
theorem not_isLittleO_exactDeformedPaper_sub_paperStarkPerturbation {m c p4 : ℝ} (hm : m ≠ 0)
    (hc : c ≠ 0) (hp4 : p4 ≠ 0) (e E_mag p2 z U : ℝ) :
    ¬((fun β : ℝ ↦ (exactDeformedPaperHamiltonian β m c e E_mag p2 p4 z U -
        (paperKineticEnergy m c p2 p4 + U)) - paperStarkPerturbation β m c e E_mag p2 p4 z)
      =o[𝓝 (0 : ℝ)] (fun β : ℝ ↦ β)) := by
  intro ho
  have hcorr := isBigO_exactDeformedPaper_sub_correctedLinearVrgup m c e E_mag p2 p4 z U
  have h2to1 : (fun β : ℝ ↦ β ^ 2) =o[𝓝 (0 : ℝ)] (fun β : ℝ ↦ β) := by
    simpa using (isLittleO_pow_id (show 1 < 2 by norm_num))
  have hlin : (fun β : ℝ ↦
      correctedLinearVrgup β m c e E_mag p2 p4 z -
        paperStarkPerturbation β m c e E_mag p2 p4 z)
      =o[𝓝 (0 : ℝ)] (fun β : ℝ ↦ β) := by
    refine (ho.sub (hcorr.trans_isLittleO h2to1)).congr' (Eventually.of_forall fun β ↦ ?_)
      EventuallyEq.rfl
    ring
  have heq : (fun β : ℝ ↦
      correctedLinearVrgup β m c e E_mag p2 p4 z -
        paperStarkPerturbation β m c e E_mag p2 p4 z) =
      fun β : ℝ ↦ (m * p4 / 4) * β := by
    ext β
    rw [← neg_sub, paperStarkPerturbation_sub_correctedLinearVrgup β hm hc]; ring
  rw [heq] at hlin
  have hcoeff : m * p4 / 4 ≠ 0 := div_ne_zero (mul_ne_zero hm hp4) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hlin.bound (div_pos (abs_pos.mpr hcoeff) two_pos))
  have hpt := hball (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ)] at hpt
  have hle : |m * p4 / 4| ≤ |m * p4 / 4| / 2 := le_of_mul_le_mul_right hpt (half_pos hδ)
  linarith [abs_pos.mpr hcoeff]

/-- Exact discrepancy between Eq. (224) and the fully corrected perturbation `correctedVrgup`. -/
theorem paperStarkPerturbation_sub_correctedVrgup (β : ℝ) {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (e E_mag p2 p4 z : ℝ) :
    paperStarkPerturbation β m c e E_mag p2 p4 z - correctedVrgup β m c e E_mag p2 p4 z =
      β * p4 * (m ^ 2 - 2) / (4 * m) := by
  simp only [paperStarkPerturbation_apply, correctedVrgup_apply]; field_simp [hm, hc]; ring

/-- Combined erratum (missing $m^2$ and $(1 - 2\beta)$ vs. $(1 - 4\beta)$):
`paperStarkPerturbation` differs from `correctedVrgup` whenever
$\beta \neq 0, m \neq 0, m^2 \neq 2, c \neq 0, p^4 \neq 0$. -/
theorem paperStarkPerturbation_ne_correctedVrgup {β m c p4 : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0)
    (hm2 : m ^ 2 ≠ 2) (hc : c ≠ 0) (hp4 : p4 ≠ 0) (e E_mag p2 z : ℝ) :
    paperStarkPerturbation β m c e E_mag p2 p4 z ≠ correctedVrgup β m c e E_mag p2 p4 z := by
  intro h
  have hsub := sub_eq_zero.mpr h
  rw [paperStarkPerturbation_sub_correctedVrgup β hm hc] at hsub
  exact absurd (div_eq_zero_iff.mp hsub) (not_or.mpr
    ⟨mul_ne_zero (mul_ne_zero hβ hp4) (sub_ne_zero.mpr hm2), mul_ne_zero (by norm_num) hm⟩)

/-- Disproof of Eq. (220) `paperHamiltonianShift` against `exactDeformedPaperHamiltonian`. -/
theorem paperHamiltonianShift_ne_exactDeformedPaper {β m c p2 p4 : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0)
    (hc : c ≠ 0)
    (hquad : β * ((m * c) ^ 4 * (p2 / (2 * m)) -
      (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
        (p4 / (8 * m * c ^ 2))) ≠ -m * p4 / 4)
    (e E_mag z U : ℝ) :
    paperHamiltonianShift β m c e E_mag p2 p4 z U ≠
      exactDeformedPaperHamiltonian β m c e E_mag p2 p4 z U := by
  intro h
  have hsub : (exactDeformedPaperHamiltonian β m c e E_mag p2 p4 z U -
      (paperKineticEnergy m c p2 p4 + U)) - correctedLinearVrgup β m c e E_mag p2 p4 z =
      paperStarkPerturbation β m c e E_mag p2 p4 z -
        correctedLinearVrgup β m c e E_mag p2 p4 z := by
    rw [← h, paperHamiltonianShift_eq_add_paperStarkPerturbation]; ring
  rw [exactDeformedPaperHamiltonian_sub_unperturbed, add_sub_cancel_left,
    paperStarkPerturbation_sub_correctedLinearVrgup β hm hc] at hsub
  have hmul : β * (β * ((m * c) ^ 4 * (p2 / (2 * m)) -
      (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
        (p4 / (8 * m * c ^ 2)))) = β * (-m * p4 / 4) := by
    calc _ = β ^ 2 * ((m * c) ^ 4 * (p2 / (2 * m)) -
          (6 * (m * c) ^ 4 - 4 * β * (m * c) ^ 6 + β ^ 2 * (m * c) ^ 8) *
            (p4 / (8 * m * c ^ 2))) := by ring
      _ = -β * m * p4 / 4 := hsub
      _ = β * (-m * p4 / 4) := by ring
  exact hquad (mul_left_cancel₀ hβ hmul)

/-- Non-vacuity witness at `β = 1 / 100, m = 2, c = 1, e = 1, E_mag = 1, p2 = 1, p4 = 1, z = 1`
establishing simultaneous distinctness of `paperStarkPerturbation`, `correctedLinearVrgup`,
`correctedVrgup`, `paperKineticEnergy` vs. `trueRelativisticKineticEnergy`, and
`paperHamiltonianShift` vs. `exactDeformedPaperHamiltonian`. -/
theorem starkPerturbation_erratum_witness :
    paperStarkPerturbation (1 / 100) 2 1 1 1 1 1 1 ≠
        correctedLinearVrgup (1 / 100) 2 1 1 1 1 1 1 ∧
      paperStarkPerturbation (1 / 100) 2 1 1 1 1 1 1 ≠
        correctedVrgup (1 / 100) 2 1 1 1 1 1 1 ∧
      paperKineticEnergy 2 1 1 1 ≠ trueRelativisticKineticEnergy 2 1 1 1 ∧
      paperHamiltonianShift (1 / 100) 2 1 1 1 1 1 1 0 ≠
        exactDeformedPaperHamiltonian (1 / 100) 2 1 1 1 1 1 1 0 :=
  ⟨paperStarkPerturbation_ne_correctedLinearVrgup (by norm_num) (by norm_num) one_ne_zero
      one_ne_zero 1 1 1 1,
    paperStarkPerturbation_ne_correctedVrgup (by norm_num) (by norm_num) (by norm_num) one_ne_zero
      one_ne_zero 1 1 1 1,
    paperKineticEnergy_ne_trueRelativistic_witness,
    paperHamiltonianShift_ne_exactDeformedPaper (by norm_num) (by norm_num) one_ne_zero
      (by norm_num) 1 1 1 0⟩

end Papers.arxiv_2505_12985
