module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isidora Rapajić, Srboljub Simić, Endre
   Süli, "Modelling Capillary Rise with a Slip Boundary Condition: Well-posedness and Long-time
   Dynamics of Solutions to Washburn's Equation", arXiv:2502.14312,
   https://arxiv.org/abs/2502.14312, DOI: https://doi.org/10.1016/j.physd.2025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2502_14312.Derivation
public import Papers.arxiv_2502_14312.WashburnExistence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Capillary Rise with Slip: Dimensional Analysis, Model Reduction, and Transformation

Dimensionless formulation, asymptotic model reductions, and the quadratic-to-semilinear
transformation for Washburn's equation with wall slip (`arXiv:2502.14312`):

1. **Dimensionless scaling and numbers**: `dimTau`, `dimOmega`, `ohnesorgeNumber`, `bondNumber`,
   `omega_eq_bond_div_ohnesorge`, `IsDimensionlessWashburnSol`, equivalence with
   `IsDimensionalWashburnSol`, uniqueness of `H ≡ 1`, and concrete physical witnesses.
2. **Power-law rescaling and model reductions**: general rescaled ODE (`t* = T / tHat`,
   `h* = H / hHat`), power-law specialization (`tHat = ω^a`, `hHat = ω^b`), exponent and limit
   theorems for all four regimes (negligible gravity, inertia, gravity and inertia with explicit
   restricted Washburn solution `√(2 t* / β)`, and viscosity), plus `Bo`/`Oh` limits.
3. **Transformation and `α = 0` boundary behavior**: forward map `u(s) = H(√ω s)^2 / 2` (`α ≥ 0`),
   inverse map `H(T) = √(2 u(T / √ω))` (`u > 0`), equivalence and round-trip identities for
   `α ∈ (0, 3 / 2]`, nonexistence of `C²` dimensionless solutions at `α = 0`, and boundary slope
   `H(T)/T → 1/√ω` refuting `H'(0) = 0` on `α = 0` transformed solutions.

## Main declarations

- Numbers & IVP: `dimTau`, `dimOmega`, `dimOmega_eq_explicit`, `ohnesorgeNumber`, `bondNumber`,
  `omega_eq_bond_div_ohnesorge`, `IsDimensionlessWashburnSol`, `isDimensionlessWashburnSol_iff`,
  `dimensionlessWashburn_ode_expanded`, `isDimensionalWashburnSol_iff_isDimensionless`,
  `isDimensionlessWashburnSol_iff_isDimensional`, `stationary_isDimensionlessWashburnSol_unique`,
  `isDimensionlessWashburnSol_const_iff`, `isDimensionlessWashburnSol_const_one`,
  `isDimensionlessWashburnSol_witness`, `not_isDimensionlessWashburnSol_const_ne`.
- Rescaling & limits: `rescaledWashburnODE_iff`, `powerRescaledWashburnODE_eq`,
  `powerRescaledWashburnODE_iff`, `negligibleGravity_exponents_iff`,
  `tendsto_negligibleGravity_lhs`, `negligibleGravity_ode_of_tendsto`,
  `negligibleInertia_exponents_iff`, `tendsto_negligibleInertia_lhs`,
  `negligibleInertia_ode_of_tendsto`,
  `negligibleGravityInertia_exponents_iff`, `tendsto_negligibleGravityInertia_lhs`,
  `negligibleGravityInertia_ode_of_tendsto`, `restrictedWashburnSol`, `restrictedWashburnSol_ode`,
  `restrictedWashburnSol_noslip_ode`, `negligibleViscosity_exponents_iff`,
  `tendsto_negligibleViscosity_coeff_atTop`, `tendsto_negligibleViscosity_lhs`,
  `negligibleViscosity_ode_of_tendsto`, `tendsto_dimOmega_nhdsGT_zero_of_bond`,
  `tendsto_dimOmega_nhdsGT_zero_of_ohnesorge_atTop`,
  `tendsto_dimOmega_nhdsGT_zero_of_bond_and_ohnesorge`,
  `tendsto_dimOmega_atTop_of_ohnesorge_nhdsGT_zero`, `tendsto_dimOmega_nhdsGT_zero_g`,
  `tendsto_dimOmega_nhdsGT_zero_mu_atTop`, `tendsto_dimOmega_atTop_mu_nhdsGT_zero`.
- Transformation & `α = 0` counterexamples:
  `isTransformedWashburnSol_of_isDimensionlessWashburnSol`,
  `isDimensionlessWashburnSol_of_isTransformedWashburnSol`,
  `pos_of_isTransformedWashburnSol_of_mem_Ioc`,
  `isDimensionlessWashburnSol_of_isTransformedWashburnSol_of_alpha_pos`,
  `roundTrip_transformed_of_dimensionless`, `roundTrip_dimensionless_of_transformed`,
  `isDimensionlessWashburnSol_iff_isTransformedWashburnSol_of_mem_Ioc`,
  `isTransformedWashburnSol_iff_isDimensionlessWashburnSol_of_mem_Ioc`,
  `dimensionlessWashburn_ode_at_zero_eq_zero`, `not_exists_isDimensionlessWashburnSol_zero`,
  `inverse_zero_at_zero`, `tendsto_inverse_zero_div`, `hasDerivWithinAt_inverse_zero`,
  `derivWithin_inverse_zero_eq`, `derivWithin_inverse_zero_ne_zero`,
  `not_hasDerivWithinAt_inverse_zero_zero`,
  `exists_isTransformedWashburnSolOn_zero_inverse_not_sol`.

## Source correspondence

- `CapillaryRiseWithSlip.tex` (`arXiv:2502.14312`):
  - Section 3: `\label{eq::dimensionless}`, `\label{newscaled_viscosity}`.
  - Section 4: `\label{lema::transformisana_jednacina}`, `\label{eq::transformisani_pocetniUslovi}`.

## Formalization Notes

- **Section 4 (`\label{lema::transformisana_jednacina}`, lines 481–507, statement discrepancy)**:
  The transformation lemma claims equivalence between the dimensionless IVP (`H(0) = α`,
  `H'(0) = 0`) and `u'' + (β/√ω) u' + √(2u) = 1` (`u(0) = α^2/2`, `u'(0) = 0`) via
  `u(s) = H(√ω s)^2 / 2` for all `α ≥ 0`. While the forward map holds for all `α ≥ 0`, at `α = 0`
  the dimensionless problem admits no `C²([0, ∞))` solution
  (`not_exists_isDimensionlessWashburnSol_zero`), whereas the transformed problem admits `C²`
  solutions vanishing at `0` (`exists_isTransformedWashburnSolOn` at `α = 0`). Applying
  `H(T) = √(2 u(T / √ω))` to any such `α = 0` solution gives `H(0) = 0` and `H(T)/T → 1/√ω ≠ 0`
  as `T → 0⁺`, violating `H'(0) = 0` (`tendsto_inverse_zero_div`,
  `exists_isTransformedWashburnSolOn_zero_inverse_not_sol`). On `α ∈ (0, 3 / 2]`, `u > 0` holds on
  `[0, ∞)` and the equivalence is exact.
-/

@[expose] public section

open Filter Set Topology

namespace CapillaryRiseWithSlip

/-! ### 1. Dimensionless Scaling, Dimensionless Numbers, and Washburn IVP -/

section DimensionlessNumbers

/-- Characteristic time scale `τ = 8 μ h_e / (ρ g R^2)` (`eq::dimensionless`). -/
noncomputable def dimTau (ρ μ g R γ θ : ℝ) : ℝ :=
  8 * μ * jurinHeight ρ g R γ θ / (ρ * g * R ^ 2)

/-- Definitional expansion of `dimTau`. -/
theorem dimTau_def (ρ μ g R γ θ : ℝ) :
    dimTau ρ μ g R γ θ = 8 * μ * jurinHeight ρ g R γ θ / (ρ * g * R ^ 2) := rfl

/-- Positivity of `dimTau` under positive physical parameters. -/
theorem dimTau_pos {ρ μ g R γ θ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (hR : 0 < R)
    (hγ : 0 < γ) (hθ : 0 < Real.cos θ) : 0 < dimTau ρ μ g R γ θ := by
  have hJ := jurinHeight_pos hρ hg hR hγ hθ; rw [dimTau_def]; positivity

/-- Nonvanishing of `dimTau` under positive physical parameters. -/
theorem dimTau_ne_zero {ρ μ g R γ θ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (hR : 0 < R)
    (hγ : 0 < γ) (hθ : 0 < Real.cos θ) : dimTau ρ μ g R γ θ ≠ 0 :=
  (dimTau_pos hρ hμ hg hR hγ hθ).ne'

/-- Dimensionless inertia-to-viscous parameter `ω = h_e / (g τ^2)` (`omega_asymp`). -/
noncomputable def dimOmega (ρ μ g R γ θ : ℝ) : ℝ :=
  jurinHeight ρ g R γ θ / (g * dimTau ρ μ g R γ θ ^ 2)

/-- Definitional expansion of `dimOmega`. -/
theorem dimOmega_def (ρ μ g R γ θ : ℝ) :
    dimOmega ρ μ g R γ θ = jurinHeight ρ g R γ θ / (g * dimTau ρ μ g R γ θ ^ 2) := rfl

/-- Positivity of `dimOmega` under positive physical parameters. -/
theorem dimOmega_pos {ρ μ g R γ θ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (hR : 0 < R)
    (hγ : 0 < γ) (hθ : 0 < Real.cos θ) : 0 < dimOmega ρ μ g R γ θ := by
  have hJ := jurinHeight_pos hρ hg hR hγ hθ; have hτ := dimTau_pos hρ hμ hg hR hγ hθ
  rw [dimOmega_def]; positivity

/-- Explicit formula `ω = ρ^2 R^4 g / (64 μ^2 h_e)` (`omega_asymp`). -/
theorem dimOmega_eq_explicit {ρ μ g R γ θ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g)
    (hR : 0 < R) (hγ : 0 < γ) (hθ : 0 < Real.cos θ) :
    dimOmega ρ μ g R γ θ = ρ ^ 2 * R ^ 4 * g / (64 * μ ^ 2 * jurinHeight ρ g R γ θ) := by
  have hJ := (jurinHeight_pos hρ hg hR hγ hθ).ne'
  rw [dimOmega_def, dimTau_def]; field_simp [hρ.ne', hμ.ne', hg.ne', hR.ne', hJ]; ring

/-- Ohnesorge number `Oh = μ / √(R ρ γ)` (`eq::omega_Bo-Oh`). -/
noncomputable def ohnesorgeNumber (ρ μ R γ : ℝ) : ℝ := μ / Real.sqrt (R * ρ * γ)

/-- Definitional expansion of `ohnesorgeNumber`. -/
theorem ohnesorgeNumber_def (ρ μ R γ : ℝ) :
    ohnesorgeNumber ρ μ R γ = μ / Real.sqrt (R * ρ * γ) := rfl

/-- Positivity of `ohnesorgeNumber` under positive physical parameters. -/
theorem ohnesorgeNumber_pos {ρ μ R γ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hR : 0 < R)
    (hγ : 0 < γ) : 0 < ohnesorgeNumber ρ μ R γ := by
  rw [ohnesorgeNumber_def]; positivity

/-- Bond (Eötvös) number `Bo = ρ g R^2 / γ` (`eq::omega_Bo-Oh`). -/
noncomputable def bondNumber (ρ g R γ : ℝ) : ℝ := ρ * g * R ^ 2 / γ

/-- Definitional expansion of `bondNumber`. -/
theorem bondNumber_def (ρ g R γ : ℝ) : bondNumber ρ g R γ = ρ * g * R ^ 2 / γ := rfl

/-- Positivity of `bondNumber` under positive physical parameters. -/
theorem bondNumber_pos {ρ g R γ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hR : 0 < R)
    (hγ : 0 < γ) : 0 < bondNumber ρ g R γ := by
  rw [bondNumber_def]; positivity

/-- Exact identity `ω = (1 / (128 cos θ)) (Bo / Oh)^2` (`eq::omega_Bo-Oh`). -/
theorem omega_eq_bond_div_ohnesorge {ρ μ g R γ θ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g)
    (hR : 0 < R) (hγ : 0 < γ) (hθ : 0 < Real.cos θ) :
    dimOmega ρ μ g R γ θ =
      (1 / (128 * Real.cos θ)) * (bondNumber ρ g R γ / ohnesorgeNumber ρ μ R γ) ^ 2 := by
  rw [dimOmega_eq_explicit hρ hμ hg hR hγ hθ, jurinHeight_def, bondNumber_def,
    ohnesorgeNumber_def, div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hsqrt_ne : Real.sqrt (R * ρ * γ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hρ.ne', hμ.ne', hg.ne', hR.ne', hγ.ne', hθ.ne', hsqrt_ne]; ring

end DimensionlessNumbers

section DimensionlessWashburn

/-- Solution predicate for the dimensionless Washburn IVP on `[0, ∞)`
(`switala_scaled_with_imemersion1`, `eq::IV_DLess`): `ω (H H')' + β H H' + H = 1`, `H(0) = α ≥ 0`,
`H'(0) = 0`, `H ≥ 0`, `H ∈ C^2([0, ∞))`, and `ω, β > 0`. -/
def IsDimensionlessWashburnSol (ω β α : ℝ) (H : ℝ → ℝ) : Prop :=
  0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ (∀ T ∈ Ici 0, 0 ≤ H T) ∧ ContDiffOn ℝ 2 H (Ici 0) ∧
    H 0 = α ∧ derivWithin H (Ici 0) 0 = 0 ∧
    ∀ T ∈ Ici 0, ω * derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) T +
      β * H T * derivWithin H (Ici 0) T + H T = 1

/-- Definitional expansion of `IsDimensionlessWashburnSol`. -/
theorem isDimensionlessWashburnSol_def (ω β α : ℝ) (H : ℝ → ℝ) :
    IsDimensionlessWashburnSol ω β α H ↔
      0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ (∀ T ∈ Ici 0, 0 ≤ H T) ∧ ContDiffOn ℝ 2 H (Ici 0) ∧
        H 0 = α ∧ derivWithin H (Ici 0) 0 = 0 ∧
        ∀ T ∈ Ici 0, ω * derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) T +
          β * H T * derivWithin H (Ici 0) T + H T = 1 :=
  Iff.rfl

@[simp, grind =]
theorem isDimensionlessWashburnSol_iff (ω β α : ℝ) (H : ℝ → ℝ) :
    IsDimensionlessWashburnSol ω β α H ↔
      0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ (∀ T ∈ Ici 0, 0 ≤ H T) ∧ ContDiffOn ℝ 2 H (Ici 0) ∧
        H 0 = α ∧ derivWithin H (Ici 0) 0 = 0 ∧
        ∀ T ∈ Ici 0, ω * derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) T +
          β * H T * derivWithin H (Ici 0) T + H T = 1 :=
  Iff.rfl

private lemma derivWithin_const_Ici (c : ℝ) {s : ℝ} (hs : s ∈ Ici 0) :
    derivWithin (fun _ : ℝ ↦ c) (Ici 0) s = 0 :=
  (hasDerivWithinAt_const s (Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 s hs)

private lemma derivWithin_const_prod_Ici (c : ℝ) {s : ℝ} (hs : s ∈ Ici 0) :
    derivWithin (fun S : ℝ ↦ c * derivWithin (fun _ : ℝ ↦ c) (Ici 0) S) (Ici 0) s = 0 := by
  have heq : EqOn (fun S : ℝ ↦ c * derivWithin (fun _ : ℝ ↦ c) (Ici 0) S) (fun _ ↦ 0) (Ici 0) :=
    fun r hr ↦ by dsimp only; rw [derivWithin_const_Ici c hr, mul_zero]
  rw [derivWithin_congr heq (heq hs), derivWithin_const_Ici 0 hs]

private lemma contDiffOn_Ici_two_derivWithin {H : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 H (Ici 0)) :
    DifferentiableOn ℝ H (Ici 0) ∧ DifferentiableOn ℝ (derivWithin H (Ici 0)) (Ici 0) ∧
      DifferentiableOn ℝ (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) := by
  have hd1 := (hc2.of_le (by norm_num)).differentiableOn one_ne_zero
  have hd2 := (hc2.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).differentiableOn one_ne_zero
  exact ⟨hd1, hd2, hd1.mul hd2⟩

/-- Product-rule expansion of `(H H')'` on `[0, ∞)` for `H ∈ C^2([0, ∞))`. -/
theorem dimensionlessWashburn_ode_expanded {H : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 H (Ici 0))
    {T : ℝ} (hT : T ∈ Ici 0) :
    derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) T =
      derivWithin H (Ici 0) T ^ 2 + H T * derivWithin (derivWithin H (Ici 0)) (Ici 0) T := by
  obtain ⟨hd1, hd2, _⟩ := contDiffOn_Ici_two_derivWithin hc2
  have hprod : HasDerivWithinAt (fun S ↦ H S * derivWithin H (Ici 0) S)
      (derivWithin H (Ici 0) T * derivWithin H (Ici 0) T +
        H T * derivWithin (derivWithin H (Ici 0)) (Ici 0) T) (Ici 0) T :=
    (hd1 T hT).hasDerivWithinAt.mul (hd2 T hT).hasDerivWithinAt
  rw [hprod.derivWithin (uniqueDiffOn_Ici 0 T hT), sq]

private lemma isDimensionlessWashburnSol_congr {ω β α : ℝ} {H₁ H₂ : ℝ → ℝ}
    (heq : EqOn H₁ H₂ (Ici 0)) :
    IsDimensionlessWashburnSol ω β α H₁ ↔ IsDimensionlessWashburnSol ω β α H₂ := by
  have hd1 : EqOn (derivWithin H₁ (Ici 0)) (derivWithin H₂ (Ici 0)) (Ici 0) := fun _ hs ↦
    derivWithin_congr heq (heq hs)
  have hprod : EqOn (fun S ↦ H₁ S * derivWithin H₁ (Ici 0) S)
      (fun S ↦ H₂ S * derivWithin H₂ (Ici 0) S) (Ici 0) := fun _ hs ↦ by
    dsimp only; rw [heq hs, hd1 hs]
  have hd2 : EqOn (derivWithin (fun S ↦ H₁ S * derivWithin H₁ (Ici 0) S) (Ici 0))
      (derivWithin (fun S ↦ H₂ S * derivWithin H₂ (Ici 0) S) (Ici 0)) (Ici 0) := fun _ hs ↦
    derivWithin_congr hprod (hprod hs)
  have h0 : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  constructor
  · rintro ⟨hω, hβ, hα, hnn, hc2, hH0, hH'0, hode⟩
    exact ⟨hω, hβ, hα, fun T hT ↦ (heq hT).symm ▸ hnn T hT, hc2.congr fun _ hT ↦ (heq hT).symm,
      (heq h0).symm ▸ hH0, (hd1 h0).symm ▸ hH'0,
      fun T hT ↦ by rw [← hd2 hT, ← heq hT, ← hd1 hT]; exact hode T hT⟩
  · rintro ⟨hω, hβ, hα, hnn, hc2, hH0, hH'0, hode⟩
    exact ⟨hω, hβ, hα, fun T hT ↦ (heq hT) ▸ hnn T hT, hc2.congr heq, (heq h0) ▸ hH0,
      (hd1 h0) ▸ hH'0, fun T hT ↦ by rw [hd2 hT, heq hT, hd1 hT]; exact hode T hT⟩

private lemma derivWithin_Ici_comp_scale {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ici 0)) {s : ℝ} (hs : s ∈ Ici 0) :
    derivWithin (fun r ↦ f (c * r)) (Ici 0) s = c * derivWithin f (Ici 0) (c * s) := by
  have hc' := (hf (c * s) (mul_nonneg hc.le hs)).hasDerivWithinAt.comp s
    (by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt)
    (fun _ hr ↦ mul_nonneg hc.le (mem_Ici.mp hr))
  have hd := hc'.derivWithin (uniqueDiffOn_Ici 0 s hs)
  dsimp [Function.comp_def] at hd; rw [hd, mul_comm]

private lemma contDiffOn_Ici_scale_mul {a c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ici 0)) (hg : ∀ s ∈ Ici 0, g s = a * f (c * s)) :
    ContDiffOn ℝ 2 g (Ici 0) :=
  (contDiffOn_const.mul (hf.comp ((contDiff_const.mul contDiff_id).contDiffOn)
    fun _ hs ↦ mul_nonneg hc.le (mem_Ici.mp hs))).congr hg

private lemma derivWithin_Ici_scale_mul {a c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ici 0)) (hg : ∀ s ∈ Ici 0, g s = a * f (c * s))
    {s : ℝ} (hs : s ∈ Ici 0) :
    derivWithin g (Ici 0) s = (a * c) * derivWithin f (Ici 0) (c * s) := by
  obtain ⟨hd1, _, _⟩ := contDiffOn_Ici_two_derivWithin hf
  have hcomp := ((hd1 (c * s) (mul_nonneg hc.le hs)).hasDerivWithinAt.comp s
    (by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt)
    (fun _ hr ↦ mul_nonneg hc.le (mem_Ici.mp hr))).const_mul a
  have hd := hcomp.derivWithin (uniqueDiffOn_Ici 0 s hs)
  dsimp [Function.comp_def] at hd
  rw [derivWithin_congr hg (hg s hs), hd]; ring

private lemma derivWithin_Ici_prod_scale_mul {a c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ici 0)) (hg : ∀ s ∈ Ici 0, g s = a * f (c * s))
    {s : ℝ} (hs : s ∈ Ici 0) :
    derivWithin (fun r ↦ g r * derivWithin g (Ici 0) r) (Ici 0) s =
      (a ^ 2 * c ^ 2) *
        derivWithin (fun S ↦ f S * derivWithin f (Ici 0) S) (Ici 0) (c * s) := by
  obtain ⟨_, _, hpd⟩ := contDiffOn_Ici_two_derivWithin hf
  have heq : EqOn (fun r ↦ g r * derivWithin g (Ici 0) r)
      (fun r ↦ (a ^ 2 * c) * (f (c * r) * derivWithin f (Ici 0) (c * r))) (Ici 0) :=
    fun r hr ↦ by dsimp only; rw [hg r hr, derivWithin_Ici_scale_mul hc hf hg hr]; ring
  have hcomp : DifferentiableWithinAt ℝ
      (fun r ↦ f (c * r) * derivWithin f (Ici 0) (c * r)) (Ici 0) s :=
    (hpd _ (mul_nonneg hc.le hs)).comp s (by fun_prop) (fun _ hr ↦ mul_nonneg hc.le (mem_Ici.mp hr))
  rw [derivWithin_congr heq (heq hs),
    (hcomp.hasDerivWithinAt.const_mul (a ^ 2 * c)).derivWithin (uniqueDiffOn_Ici 0 s hs),
    derivWithin_Ici_comp_scale hc hpd hs]
  ring

private lemma dimensionalWashburn_lhs_eq_scaled {ρ μ β g R γ θ : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (hR : 0 < R) (hγ : 0 < γ) (hθ : 0 < Real.cos θ)
    {h : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 h (Ici 0)) {T : ℝ} (hT : T ∈ Ici 0) :
    dimOmega ρ μ g R γ θ * derivWithin (fun S ↦
          (h (dimTau ρ μ g R γ θ * S) / jurinHeight ρ g R γ θ) *
            derivWithin (fun R_1 ↦ h (dimTau ρ μ g R γ θ * R_1) / jurinHeight ρ g R γ θ)
              (Ici 0) S) (Ici 0) T +
        β * (h (dimTau ρ μ g R γ θ * T) / jurinHeight ρ g R γ θ) *
          derivWithin (fun R_1 ↦ h (dimTau ρ μ g R γ θ * R_1) / jurinHeight ρ g R γ θ)
            (Ici 0) T +
        h (dimTau ρ μ g R γ θ * T) / jurinHeight ρ g R γ θ =
      (derivWithin (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) (Ici 0)
            (dimTau ρ μ g R γ θ * T) +
          (8 * μ * β / R ^ 2) * h (dimTau ρ μ g R γ θ * T) *
            derivWithin h (Ici 0) (dimTau ρ μ g R γ θ * T) +
          ρ * g * h (dimTau ρ μ g R γ θ * T)) / (ρ * g * jurinHeight ρ g R γ θ) := by
  have hhₑ := jurinHeight_pos hρ hg hR hγ hθ
  have hτ := dimTau_pos hρ hμ hg hR hγ hθ
  have hτT : dimTau ρ μ g R γ θ * T ∈ Ici 0 := mul_nonneg hτ.le hT
  have hHeq : ∀ S ∈ Ici 0, h (dimTau ρ μ g R γ θ * S) / jurinHeight ρ g R γ θ =
      (jurinHeight ρ g R γ θ)⁻¹ * h (dimTau ρ μ g R γ θ * S) := fun _ _ ↦ div_eq_inv_mul _ _
  obtain ⟨_, _, hpd⟩ := contDiffOn_Ici_two_derivWithin hc2
  have hρ_inert :
      derivWithin (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) (Ici 0) (dimTau ρ μ g R γ θ * T) =
        ρ * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0)
          (dimTau ρ μ g R γ θ * T) := by
    have heq_fn : (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) =
        fun s ↦ ρ * (h s * derivWithin h (Ici 0) s) := funext fun _ ↦ by ring
    rw [heq_fn, ((hpd _ hτT).hasDerivWithinAt.const_mul ρ).derivWithin (uniqueDiffOn_Ici 0 _ hτT)]
  rw [derivWithin_Ici_prod_scale_mul hτ hc2 hHeq hT, derivWithin_Ici_scale_mul hτ hc2 hHeq hT,
    hρ_inert, dimOmega_def, dimTau_def]
  field_simp [hρ.ne', hμ.ne', hg.ne', hR.ne', hhₑ.ne', hτ.ne']

/-- Equivalence between the dimensional Washburn IVP for `h` and the dimensionless Washburn IVP
for `H(T) = h(τ T) / h_e` (`eq::dimensionless`, `switala_scaled_with_imemersion1`). -/
theorem isDimensionalWashburnSol_iff_isDimensionless {ρ μ β g R γ θ h₀ : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (hR : 0 < R) (hγ : 0 < γ)
    (hθ : 0 < Real.cos θ) (h : ℝ → ℝ) :
    IsDimensionalWashburnSol ρ μ β g R γ θ h₀ h ↔
      IsDimensionlessWashburnSol (dimOmega ρ μ g R γ θ) β
        (h₀ / jurinHeight ρ g R γ θ)
        (fun T ↦ h (dimTau ρ μ g R γ θ * T) / jurinHeight ρ g R γ θ) := by
  set hₑ := jurinHeight ρ g R γ θ; set τ := dimTau ρ μ g R γ θ
  set ω := dimOmega ρ μ g R γ θ; set H : ℝ → ℝ := fun T ↦ h (τ * T) / hₑ
  have hhₑ := jurinHeight_pos hρ hg hR hγ hθ; have hτ := dimTau_pos hρ hμ hg hR hγ hθ
  have hω := dimOmega_pos hρ hμ hg hR hγ hθ
  have hcap : capillaryPressureDrop γ θ R = ρ * g * hₑ := by
    dsimp [hₑ]; rw [capillaryPressureDrop_def, jurinHeight_def]; field_simp [hρ.ne', hg.ne', hR.ne']
  have hHeq : ∀ T ∈ Ici 0, H T = hₑ⁻¹ * h (τ * T) := fun _ _ ↦ div_eq_inv_mul _ _
  have hheq' : ∀ t ∈ Ici 0, h t = hₑ * H (τ⁻¹ * t) := fun t _ ↦ by
    dsimp [H]; rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul, mul_div_cancel₀ _ hhₑ.ne']
  constructor
  · rintro ⟨_, _, hβ, _, _, _, _, hh₀, hhnn, hc2, hh0, hh'0, hode⟩
    refine ⟨hω, hβ, div_nonneg hh₀ hhₑ.le, fun T hT ↦
      div_nonneg (hhnn (τ * T) (mul_nonneg hτ.le hT)) hhₑ.le,
      contDiffOn_Ici_scale_mul hτ hc2 hHeq, by simp [H, hh0], ?_, fun T hT ↦ ?_⟩
    · rw [derivWithin_Ici_scale_mul hτ hc2 hHeq (mem_Ici.mpr le_rfl), mul_zero, hh'0, mul_zero]
    · rw [dimensionalWashburn_lhs_eq_scaled hρ hμ hg hR hγ hθ hc2 hT,
        hode (τ * T) (mul_nonneg hτ.le hT), hcap, div_self (by positivity)]
  · rintro ⟨_, hβ, hα, hHnn, hHc2, hH0, hH'0, hode⟩
    have hτinv : 0 < τ⁻¹ := inv_pos.mpr hτ
    have hhc2 := contDiffOn_Ici_scale_mul hτinv hHc2 hheq'
    refine ⟨hρ, hμ, hβ, hg, hR, hγ, hθ,
      (div_nonneg_iff.mp hα).elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith [hhₑ]),
      fun t ht ↦ by
        rw [hheq' t ht]; exact mul_nonneg hhₑ.le (hHnn (τ⁻¹ * t) (mul_nonneg hτinv.le ht)),
      hhc2, ?_, ?_, fun t ht ↦ ?_⟩
    · dsimp [H] at hH0; rw [mul_zero] at hH0
      exact mul_right_cancel₀ hhₑ.ne' ((div_eq_div_iff hhₑ.ne' hhₑ.ne').mp hH0)
    · rw [derivWithin_Ici_scale_mul hτinv hHc2 hheq' (mem_Ici.mpr le_rfl), mul_zero, hH'0, mul_zero]
    · have hτt : τ⁻¹ * t ∈ Ici 0 := mul_nonneg hτinv.le ht
      have hsc := dimensionalWashburn_lhs_eq_scaled (β := β) hρ hμ hg hR hγ hθ hhc2 hτt
      have ht_eq : dimTau ρ μ g R γ θ * (τ⁻¹ * t) = t := by dsimp [τ]; field_simp [hτ.ne']
      have hode_t := hode (τ⁻¹ * t) hτt
      dsimp only [H, ω, τ, hₑ] at hode_t
      rw [hode_t, ht_eq] at hsc; rw [hcap]
      have hden : 0 < ρ * g * jurinHeight ρ g R γ θ := by positivity
      simpa [one_mul, hₑ] using ((eq_div_iff hden.ne').mp hsc).symm

/-- Inverse equivalence between `IsDimensionlessWashburnSol` for `H` and
`IsDimensionalWashburnSol` for `h(t) = h_e H(t / τ)` (`eq::dimensionless`). -/
theorem isDimensionlessWashburnSol_iff_isDimensional {ρ μ β g R γ θ h₀ : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (hR : 0 < R) (hγ : 0 < γ)
    (hθ : 0 < Real.cos θ) (H : ℝ → ℝ) :
    IsDimensionlessWashburnSol (dimOmega ρ μ g R γ θ) β (h₀ / jurinHeight ρ g R γ θ) H ↔
      IsDimensionalWashburnSol ρ μ β g R γ θ h₀
        (fun t ↦ jurinHeight ρ g R γ θ * H (t / dimTau ρ μ g R γ θ)) := by
  have hhₑ := (jurinHeight_pos hρ hg hR hγ hθ).ne'; have hτ := dimTau_ne_zero hρ hμ hg hR hγ hθ
  have heq : (fun T ↦ (jurinHeight ρ g R γ θ * H (dimTau ρ μ g R γ θ * T / dimTau ρ μ g R γ θ)) /
      jurinHeight ρ g R γ θ) = H := by
    ext T; rw [mul_div_cancel_left₀ _ hτ, mul_div_cancel_left₀ _ hhₑ]
  rw [isDimensionalWashburnSol_iff_isDimensionless hρ hμ hg hR hγ hθ
    (fun t ↦ jurinHeight ρ g R γ θ * H (t / dimTau ρ μ g R γ θ)), heq]

/-- Uniqueness of the dimensionless stationary solution `H ≡ 1` (`eq::Jurin_DLess`). -/
theorem stationary_isDimensionlessWashburnSol_unique {ω β α c : ℝ}
    (hsol : IsDimensionlessWashburnSol ω β α (fun _ ↦ c)) : c = 1 := by
  have h0_mem : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  have h0 := hsol.2.2.2.2.2.2.2 0 h0_mem
  rw [derivWithin_const_prod_Ici c h0_mem, derivWithin_const_Ici c h0_mem] at h0; simpa using h0

/-- Characterization of constant dimensionless Washburn solutions (`eq::Jurin_DLess`). -/
theorem isDimensionlessWashburnSol_const_iff {ω β α c : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hα : 0 ≤ α) :
    IsDimensionlessWashburnSol ω β α (fun _ ↦ c) ↔ c = 1 ∧ α = 1 := by
  constructor
  · intro hsol; have heq := stationary_isDimensionlessWashburnSol_unique hsol
    exact ⟨heq, hsol.2.2.2.2.2.1.symm.trans heq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hω, hβ, hα, fun _ _ ↦ zero_le_one, contDiffOn_const, rfl,
      derivWithin_const_Ici 1 (mem_Ici.mpr le_rfl), fun T hT ↦ ?_⟩
    rw [derivWithin_const_prod_Ici 1 hT, derivWithin_const_Ici 1 hT]; simp

/-- The constant equilibrium height `H ≡ 1` solves `IsDimensionlessWashburnSol ω β 1` for every
`ω > 0` and `β > 0` (`eq::Jurin_DLess`). -/
theorem isDimensionlessWashburnSol_const_one {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    IsDimensionlessWashburnSol ω β 1 (fun _ ↦ 1) :=
  (isDimensionlessWashburnSol_const_iff hω hβ zero_le_one).mpr ⟨rfl, rfl⟩

/-- Physical non-vacuity witness transferring `isDimensionalWashburnSol_witness` to the
dimensionless problem (`ρ = μ = g = R = γ = 1`, `θ = 0`, `L = 1`, `β = 1/5`, `τ = 16`,
`ω = 1/128`, `H ≡ 1`). -/
theorem isDimensionlessWashburnSol_witness :
    slipParameter 1 1 = 1 / 5 ∧ jurinHeight 1 1 1 1 0 = 2 ∧
      dimTau 1 1 1 1 1 0 = 16 ∧ dimOmega 1 1 1 1 1 0 = 1 / 128 ∧
      IsDimensionlessWashburnSol (1 / 128) (1 / 5) 1 (fun _ ↦ 1) := by
  obtain ⟨hβ, hdim⟩ := isDimensionalWashburnSol_witness
  have hJ : jurinHeight 1 1 1 1 0 = 2 := by rw [jurinHeight_def, Real.cos_zero]; norm_num
  have hτ : dimTau 1 1 1 1 1 0 = 16 := by rw [dimTau_def, hJ]; norm_num
  have hω : dimOmega 1 1 1 1 1 0 = 1 / 128 := by rw [dimOmega_def, hJ, hτ]; norm_num
  have hdl := (isDimensionalWashburnSol_iff_isDimensionless (ρ := 1) (μ := 1)
    (β := slipParameter 1 1) (g := 1) (R := 1) (γ := 1) (θ := 0) (h₀ := 2)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by simp) (fun _ ↦ 2)).mp hdim
  rw [hω, hβ, hJ, show (2 : ℝ) / 2 = 1 by norm_num] at hdl
  exact ⟨hβ, hJ, hτ, hω, hdl⟩

/-- Negative non-tautology witness: with the same dimensionless parameters, `H ≡ 2` fails
`IsDimensionlessWashburnSol`. -/
theorem not_isDimensionlessWashburnSol_const_ne :
    ¬ IsDimensionlessWashburnSol (1 / 128) (1 / 5) 1 (fun _ ↦ 2) := fun hsol ↦ by
  have heq := stationary_isDimensionlessWashburnSol_unique hsol; norm_num at heq

end DimensionlessWashburn

/-! ### 2. Power-Law Rescaling and Asymptotic Model Reductions -/

section ModelReduction

private lemma rescaledWashburnLHS_eq {ω β tHat hHat tStar : ℝ} (htHat : 0 < tHat) (hhHat : 0 < hHat)
    {H hStar : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (Ici 0))
    (hhStar : ∀ s ∈ Ici 0, hStar s = H (tHat * s) / hHat) (htStar : tStar ∈ Ici 0) :
    ω * (hHat ^ 2 / tHat ^ 2) *
        derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
      β * (hHat ^ 2 / tHat) * hStar tStar * derivWithin hStar (Ici 0) tStar + hHat * hStar tStar =
    ω * derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) (tHat * tStar) +
      β * H (tHat * tStar) * derivWithin H (Ici 0) (tHat * tStar) + H (tHat * tStar) := by
  have hmul : ∀ s ∈ Ici 0, hStar s = hHat⁻¹ * H (tHat * s) := fun s hs ↦ by
    rw [hhStar s hs, div_eq_inv_mul]
  rw [derivWithin_Ici_prod_scale_mul htHat hH hmul htStar,
    derivWithin_Ici_scale_mul htHat hH hmul htStar, hhStar tStar htStar]
  field_simp [htHat.ne', hhHat.ne']

/-- Equivalence between the dimensionless Washburn ODE at `tHat * tStar`
(`switala_scaled_with_imemersion1`) and the rescaled ODE at `tStar` (`newscaled`) for
`hStar(s) = H(tHat * s) / hHat` with `tHat > 0` and `hHat > 0`. -/
theorem rescaledWashburnODE_iff {ω β tHat hHat tStar : ℝ} (htHat : 0 < tHat) (hhHat : 0 < hHat)
    {H hStar : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (Ici 0))
    (hhStar : ∀ s ∈ Ici 0, hStar s = H (tHat * s) / hHat) (htStar : tStar ∈ Ici 0) :
    ω * derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) (tHat * tStar) +
        β * H (tHat * tStar) * derivWithin H (Ici 0) (tHat * tStar) + H (tHat * tStar) = 1 ↔
      ω * (hHat ^ 2 / tHat ^ 2) *
          derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
        β * (hHat ^ 2 / tHat) * hStar tStar * derivWithin hStar (Ici 0) tStar +
        hHat * hStar tStar = 1 := by
  rw [rescaledWashburnLHS_eq htHat hhHat hH hhStar htStar]

/-- Power-law rescaling identity (`newscaled_omega`): for `ω > 0` and `tHat = ω ^ a`,
`hHat = ω ^ b`, the dimensionless Washburn ODE LHS at `ω ^ a * tStar` equals
`ω^(2b+1-2a) (h* h*')' + ω^(2b-a) β h* h*' + ω^b h*` at `tStar`. -/
theorem powerRescaledWashburnODE_eq {ω β a b tStar : ℝ} (hω : 0 < ω) {H hStar : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (Ici 0))
    (hhStar : ∀ s ∈ Ici 0, hStar s = H (ω ^ a * s) / ω ^ b) (htStar : tStar ∈ Ici 0) :
    ω * derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) (ω ^ a * tStar) +
        β * H (ω ^ a * tStar) * derivWithin H (Ici 0) (ω ^ a * tStar) + H (ω ^ a * tStar) =
      ω ^ (2 * b + 1 - 2 * a) *
          derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
        ω ^ (2 * b - a) * β * hStar tStar * derivWithin hStar (Ici 0) tStar +
        ω ^ b * hStar tStar := by
  rw [← rescaledWashburnLHS_eq (Real.rpow_pos_of_pos hω a) (Real.rpow_pos_of_pos hω b)
    hH hhStar htStar]
  have hc1 : ω ^ (2 * b + 1 - 2 * a) = ω * ((ω ^ b) ^ 2 / (ω ^ a) ^ 2) := by
    rw [← Real.rpow_two (ω ^ b), ← Real.rpow_two (ω ^ a), ← Real.rpow_mul hω.le,
      ← Real.rpow_mul hω.le, mul_comm b 2, mul_comm a 2, Real.rpow_sub hω, Real.rpow_add hω,
      Real.rpow_one]
    ring
  have hc2 : ω ^ (2 * b - a) = (ω ^ b) ^ 2 / ω ^ a := by
    rw [← Real.rpow_two (ω ^ b), ← Real.rpow_mul hω.le, mul_comm b 2, Real.rpow_sub hω]
  rw [hc1, hc2]; ring

/-- Equivalence form of `powerRescaledWashburnODE_eq` (`newscaled_omega`). -/
theorem powerRescaledWashburnODE_iff {ω β a b tStar : ℝ} (hω : 0 < ω) {H hStar : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (Ici 0))
    (hhStar : ∀ s ∈ Ici 0, hStar s = H (ω ^ a * s) / ω ^ b) (htStar : tStar ∈ Ici 0) :
    ω * derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) (ω ^ a * tStar) +
        β * H (ω ^ a * tStar) * derivWithin H (Ici 0) (ω ^ a * tStar) + H (ω ^ a * tStar) = 1 ↔
      ω ^ (2 * b + 1 - 2 * a) *
          derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
        ω ^ (2 * b - a) * β * hStar tStar * derivWithin hStar (Ici 0) tStar +
        ω ^ b * hStar tStar = 1 := by
  rw [powerRescaledWashburnODE_eq hω hH hhStar htStar]

private lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ω : ℝ ↦ ω ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  simpa [Real.zero_rpow hp.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_eq_zero {l : Filter ℝ} {e : ℝ} (he : e = 0) :
    Tendsto (fun ω : ℝ ↦ ω ^ e) l (𝓝 1) := by
  subst he; simpa using tendsto_const_nhds

private lemma tendsto_rpow_eq_one_nhdsGT {e : ℝ} (he : e = 1) :
    Tendsto (fun ω : ℝ ↦ ω ^ e) (𝓝[>] 0) (𝓝 0) := by
  subst he; simp only [Real.rpow_one]; exact tendsto_id.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_eq_neg_half_atTop {e : ℝ} (he : e = -(1 / 2)) :
    Tendsto (fun ω : ℝ ↦ ω ^ e) atTop (𝓝 0) := by
  subst he; exact tendsto_rpow_neg_atTop (by norm_num)

private lemma tendsto_powerRescaled_lhs {l : Filter ℝ} {a b β tStar c₁ c₂ c₃ : ℝ}
    {hStar : ℝ → ℝ → ℝ} {hLim : ℝ → ℝ}
    (hc1 : Tendsto (fun ω : ℝ ↦ ω ^ (2 * b + 1 - 2 * a)) l (𝓝 c₁))
    (hc2 : Tendsto (fun ω : ℝ ↦ ω ^ (2 * b - a)) l (𝓝 c₂))
    (hc3 : Tendsto (fun ω : ℝ ↦ ω ^ b) l (𝓝 c₃))
    (hh : Tendsto (fun ω ↦ hStar ω tStar) l (𝓝 (hLim tStar)))
    (hd : Tendsto (fun ω ↦ derivWithin (hStar ω) (Ici 0) tStar) l
      (𝓝 (derivWithin hLim (Ici 0) tStar)))
    (hdd : Tendsto (fun ω ↦ derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s)
      (Ici 0) tStar) l
      (𝓝 (derivWithin (fun s ↦ hLim s * derivWithin hLim (Ici 0) s) (Ici 0) tStar))) :
    Tendsto (fun ω ↦
        ω ^ (2 * b + 1 - 2 * a) *
            derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s) (Ici 0) tStar +
          ω ^ (2 * b - a) * β * hStar ω tStar * derivWithin (hStar ω) (Ici 0) tStar +
          ω ^ b * hStar ω tStar) l
      (𝓝 (c₁ * derivWithin (fun s ↦ hLim s * derivWithin hLim (Ici 0) s) (Ici 0) tStar +
        c₂ * β * hLim tStar * derivWithin hLim (Ici 0) tStar + c₃ * hLim tStar)) :=
  (((hc1.mul hdd).add (((hc2.mul_const β).mul hh).mul hd)).add (hc3.mul hh))

/-- Case 1 (negligible gravity) exponent balance: `2b + 1 - 2a = 0 ∧ 2b - a = 0 ↔ a = 1 ∧ b = 1/2`.
-/
theorem negligibleGravity_exponents_iff (a b : ℝ) :
    2 * b + 1 - 2 * a = 0 ∧ 2 * b - a = 0 ↔ a = 1 ∧ b = 1 / 2 := by
  constructor <;> intro h <;> constructor <;> linarith

/-- Case 1 (negligible gravity) operator limit as `ω → 0⁺` (`newscaled_gravity`). -/
theorem tendsto_negligibleGravity_lhs (β tStar : ℝ) (hStar : ℝ → ℝ) :
    Tendsto (fun ω : ℝ ↦
        ω ^ (2 * (1 / 2 : ℝ) + 1 - 2 * 1) *
            derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
          ω ^ (2 * (1 / 2 : ℝ) - 1) * β * hStar tStar * derivWithin hStar (Ici 0) tStar +
          ω ^ (1 / 2 : ℝ) * hStar tStar)
      (𝓝[>] 0) (𝓝 (derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
        β * hStar tStar * derivWithin hStar (Ici 0) tStar)) := by
  simpa using tendsto_powerRescaled_lhs (l := 𝓝[>] 0) (a := 1) (b := 1 / 2) (β := β)
    (tStar := tStar) (c₁ := 1) (c₂ := 1) (c₃ := 0) (hStar := fun _ ↦ hStar) (hLim := hStar)
    (tendsto_rpow_eq_zero (by norm_num)) (tendsto_rpow_eq_zero (by norm_num))
    (tendsto_rpow_pos_nhdsGT_zero (by norm_num))
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

/-- Case 1 (negligible gravity) ODE reduction (`newscaled_gravity`). -/
theorem negligibleGravity_ode_of_tendsto {β tStar : ℝ} {hStar : ℝ → ℝ → ℝ} {hLim : ℝ → ℝ}
    (hode : ∀ᶠ ω in 𝓝[>] 0,
      ω ^ (2 * (1 / 2 : ℝ) + 1 - 2 * 1) *
          derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s) (Ici 0) tStar +
        ω ^ (2 * (1 / 2 : ℝ) - 1) * β * hStar ω tStar * derivWithin (hStar ω) (Ici 0) tStar +
        ω ^ (1 / 2 : ℝ) * hStar ω tStar = 1)
    (hh : Tendsto (fun ω ↦ hStar ω tStar) (𝓝[>] 0) (𝓝 (hLim tStar)))
    (hd : Tendsto (fun ω ↦ derivWithin (hStar ω) (Ici 0) tStar) (𝓝[>] 0)
      (𝓝 (derivWithin hLim (Ici 0) tStar)))
    (hdd : Tendsto (fun ω ↦ derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s)
      (Ici 0) tStar) (𝓝[>] 0)
      (𝓝 (derivWithin (fun s ↦ hLim s * derivWithin hLim (Ici 0) s) (Ici 0) tStar))) :
    derivWithin (fun s ↦ hLim s * derivWithin hLim (Ici 0) s) (Ici 0) tStar +
      β * hLim tStar * derivWithin hLim (Ici 0) tStar = 1 := by
  have hlim := tendsto_powerRescaled_lhs (l := 𝓝[>] 0) (a := 1) (b := 1 / 2) (β := β)
    (tStar := tStar) (c₁ := 1) (c₂ := 1) (c₃ := 0) (tendsto_rpow_eq_zero (by norm_num))
    (tendsto_rpow_eq_zero (by norm_num)) (tendsto_rpow_pos_nhdsGT_zero (by norm_num)) hh hd hdd
  simpa using tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hode.mono fun _ h ↦ h.symm))

/-- Case 2 (negligible inertia) exponent balance: `2b - a = 0 ∧ b = 0 ↔ a = 0 ∧ b = 0`. -/
theorem negligibleInertia_exponents_iff (a b : ℝ) : 2 * b - a = 0 ∧ b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor <;> intro h <;> constructor <;> linarith

/-- Case 2 (negligible inertia) operator limit as `ω → 0⁺` (`newscaled_inertia`). -/
theorem tendsto_negligibleInertia_lhs (β tStar : ℝ) (hStar : ℝ → ℝ) :
    Tendsto (fun ω : ℝ ↦
        ω ^ (2 * (0 : ℝ) + 1 - 2 * 0) *
            derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
          ω ^ (2 * (0 : ℝ) - 0) * β * hStar tStar * derivWithin hStar (Ici 0) tStar +
          ω ^ (0 : ℝ) * hStar tStar)
      (𝓝[>] 0) (𝓝 (β * hStar tStar * derivWithin hStar (Ici 0) tStar + hStar tStar)) := by
  simpa using tendsto_powerRescaled_lhs (l := 𝓝[>] 0) (a := 0) (b := 0) (β := β)
    (tStar := tStar) (c₁ := 0) (c₂ := 1) (c₃ := 1) (hStar := fun _ ↦ hStar) (hLim := hStar)
    (tendsto_rpow_eq_one_nhdsGT (by norm_num)) (tendsto_rpow_eq_zero (by norm_num))
    (tendsto_rpow_eq_zero rfl) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

/-- Case 2 (negligible inertia) ODE reduction (`newscaled_inertia`). -/
theorem negligibleInertia_ode_of_tendsto {β tStar : ℝ} {hStar : ℝ → ℝ → ℝ} {hLim : ℝ → ℝ}
    (hode : ∀ᶠ ω in 𝓝[>] 0,
      ω ^ (2 * (0 : ℝ) + 1 - 2 * 0) *
          derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s) (Ici 0) tStar +
        ω ^ (2 * (0 : ℝ) - 0) * β * hStar ω tStar * derivWithin (hStar ω) (Ici 0) tStar +
        ω ^ (0 : ℝ) * hStar ω tStar = 1)
    (hh : Tendsto (fun ω ↦ hStar ω tStar) (𝓝[>] 0) (𝓝 (hLim tStar)))
    (hd : Tendsto (fun ω ↦ derivWithin (hStar ω) (Ici 0) tStar) (𝓝[>] 0)
      (𝓝 (derivWithin hLim (Ici 0) tStar)))
    (hdd : Tendsto (fun ω ↦ derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s)
      (Ici 0) tStar) (𝓝[>] 0)
      (𝓝 (derivWithin (fun s ↦ hLim s * derivWithin hLim (Ici 0) s) (Ici 0) tStar))) :
    β * hLim tStar * derivWithin hLim (Ici 0) tStar + hLim tStar = 1 := by
  have hlim := tendsto_powerRescaled_lhs (l := 𝓝[>] 0) (a := 0) (b := 0) (β := β)
    (tStar := tStar) (c₁ := 0) (c₂ := 1) (c₃ := 1)
    (tendsto_rpow_eq_one_nhdsGT (by norm_num)) (tendsto_rpow_eq_zero (by norm_num))
    (tendsto_rpow_eq_zero rfl) hh hd hdd
  simpa using tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hode.mono fun _ h ↦ h.symm))

/-- Case 3 (negligible gravity and inertia) exponent characterization:
`2b - a = 0 ∧ 0 < 2b + 1 - 2a ∧ 0 < b ↔ a ∈ (0, 1) ∧ b ∈ (0, 1/2) ∧ a = 2b`. -/
theorem negligibleGravityInertia_exponents_iff (a b : ℝ) :
    (2 * b - a = 0 ∧ 0 < 2 * b + 1 - 2 * a ∧ 0 < b) ↔
      a ∈ Ioo 0 1 ∧ b ∈ Ioo 0 (1 / 2) ∧ a = 2 * b := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨h3, by linarith⟩, by linarith⟩
  · rintro ⟨_, hb, hab⟩; exact ⟨by linarith, by linarith [hb.2], hb.1⟩

/-- Case 3 (negligible gravity and inertia) operator limit as `ω → 0⁺`
(`newscaled_gravity+inertia`). -/
theorem tendsto_negligibleGravityInertia_lhs {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 (1 / 2))
    (hab : a = 2 * b) (β tStar : ℝ) (hStar : ℝ → ℝ) :
    Tendsto (fun ω : ℝ ↦
        ω ^ (2 * b + 1 - 2 * a) *
            derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
          ω ^ (2 * b - a) * β * hStar tStar * derivWithin hStar (Ici 0) tStar +
          ω ^ b * hStar tStar)
      (𝓝[>] 0) (𝓝 (β * hStar tStar * derivWithin hStar (Ici 0) tStar)) := by
  simpa using tendsto_powerRescaled_lhs (l := 𝓝[>] 0) (a := a) (b := b) (β := β)
    (tStar := tStar) (c₁ := 0) (c₂ := 1) (c₃ := 0) (hStar := fun _ ↦ hStar) (hLim := hStar)
    (tendsto_rpow_pos_nhdsGT_zero (by linarith [ha.2, hab])) (tendsto_rpow_eq_zero (by linarith))
    (tendsto_rpow_pos_nhdsGT_zero hb.1) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

/-- Case 3 (negligible gravity and inertia) ODE reduction (`newscaled_gravity+inertia`). -/
theorem negligibleGravityInertia_ode_of_tendsto {a b β tStar : ℝ} (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 (1 / 2)) (hab : a = 2 * b) {hStar : ℝ → ℝ → ℝ} {hLim : ℝ → ℝ}
    (hode : ∀ᶠ ω in 𝓝[>] 0,
      ω ^ (2 * b + 1 - 2 * a) *
          derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s) (Ici 0) tStar +
        ω ^ (2 * b - a) * β * hStar ω tStar * derivWithin (hStar ω) (Ici 0) tStar +
        ω ^ b * hStar ω tStar = 1)
    (hh : Tendsto (fun ω ↦ hStar ω tStar) (𝓝[>] 0) (𝓝 (hLim tStar)))
    (hd : Tendsto (fun ω ↦ derivWithin (hStar ω) (Ici 0) tStar) (𝓝[>] 0)
      (𝓝 (derivWithin hLim (Ici 0) tStar)))
    (hdd : Tendsto (fun ω ↦ derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s)
      (Ici 0) tStar) (𝓝[>] 0)
      (𝓝 (derivWithin (fun s ↦ hLim s * derivWithin hLim (Ici 0) s) (Ici 0) tStar))) :
    β * hLim tStar * derivWithin hLim (Ici 0) tStar = 1 := by
  have hlim := tendsto_powerRescaled_lhs (l := 𝓝[>] 0) (a := a) (b := b) (β := β)
    (tStar := tStar) (c₁ := 0) (c₂ := 1) (c₃ := 0)
    (tendsto_rpow_pos_nhdsGT_zero (by linarith [ha.2, hab])) (tendsto_rpow_eq_zero (by linarith))
    (tendsto_rpow_pos_nhdsGT_zero hb.1) hh hd hdd
  simpa using tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hode.mono fun _ h ↦ h.symm))

/-- Restricted Washburn explicit profile `h*(t*) = √(2 t* / β)` (`newscaled_gravity+inertia`). -/
noncomputable def restrictedWashburnSol (β tStar : ℝ) : ℝ := Real.sqrt (2 * tStar / β)

/-- Definitional expansion of `restrictedWashburnSol`. -/
theorem restrictedWashburnSol_def (β tStar : ℝ) :
    restrictedWashburnSol β tStar = Real.sqrt (2 * tStar / β) := rfl

/-- Explicit verification that `h*(t*) = √(2 t* / β)` solves `β h* (h*)' = 1` on `(0, ∞)`
for every `β > 0` (`newscaled_gravity+inertia`). -/
theorem restrictedWashburnSol_ode {β tStar : ℝ} (hβ : 0 < β) (ht : tStar ∈ Ioi 0) :
    β * restrictedWashburnSol β tStar *
      derivWithin (restrictedWashburnSol β) (Ioi 0) tStar = 1 := by
  have harg : 0 < 2 * tStar / β := div_pos (mul_pos two_pos (mem_Ioi.mp ht)) hβ
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s / β) (2 / β) tStar := by
    simpa [mul_div_assoc] using (((hasDerivAt_id tStar).const_mul 2).div_const β)
  have hd_sq : HasDerivWithinAt (fun s ↦ Real.sqrt (2 * s / β))
      ((2 / β) / (2 * Real.sqrt (2 * tStar / β))) (Ioi 0) tStar :=
    (hd_lin.sqrt harg.ne').hasDerivWithinAt
  have hfn : restrictedWashburnSol β = fun s ↦ Real.sqrt (2 * s / β) := rfl
  rw [hfn, hd_sq.derivWithin (uniqueDiffOn_Ioi 0 tStar ht)]
  have hsq_ne : Real.sqrt (2 * tStar / β) ≠ 0 := (Real.sqrt_pos.mpr harg).ne'
  field_simp [hβ.ne', hsq_ne]

/-- No-slip (`β = 1`) specialization of `restrictedWashburnSol_ode`: `h*(t*) = √(2 t*)` satisfies
`h* (h*)' = 1` on `(0, ∞)` (`newscaled_gravity+inertia`). -/
theorem restrictedWashburnSol_noslip_ode {tStar : ℝ} (ht : tStar ∈ Ioi 0) :
    restrictedWashburnSol 1 tStar * derivWithin (restrictedWashburnSol 1) (Ioi 0) tStar = 1 := by
  simpa using restrictedWashburnSol_ode zero_lt_one ht

/-- Case 4 (negligible viscosity) exponent balance: `2b + 1 - 2a = 0 ∧ b = 0 ↔ a = 1/2 ∧ b = 0`. -/
theorem negligibleViscosity_exponents_iff (a b : ℝ) :
    2 * b + 1 - 2 * a = 0 ∧ b = 0 ↔ a = 1 / 2 ∧ b = 0 := by
  constructor <;> intro h <;> constructor <;> linarith

/-- In Case 4 (`a = 1/2, b = 0`), the viscous coefficient `ω^(-1/2)` blows up as `ω → 0⁺`
(`newscaled_viscosity`). -/
theorem tendsto_negligibleViscosity_coeff_atTop :
    Tendsto (fun ω : ℝ ↦ ω ^ (-1 / 2 : ℝ)) (𝓝[>] 0) atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by norm_num)

/-- Case 4 (negligible viscosity) operator limit as `ω → ∞` (`newscaled_viscosity`). -/
theorem tendsto_negligibleViscosity_lhs (β tStar : ℝ) (hStar : ℝ → ℝ) :
    Tendsto (fun ω : ℝ ↦
        ω ^ (2 * (0 : ℝ) + 1 - 2 * (1 / 2)) *
            derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
          ω ^ (2 * (0 : ℝ) - (1 / 2)) * β * hStar tStar * derivWithin hStar (Ici 0) tStar +
          ω ^ (0 : ℝ) * hStar tStar)
      atTop (𝓝 (derivWithin (fun s ↦ hStar s * derivWithin hStar (Ici 0) s) (Ici 0) tStar +
        hStar tStar)) := by
  simpa using tendsto_powerRescaled_lhs (l := atTop) (a := 1 / 2) (b := 0) (β := β)
    (tStar := tStar) (c₁ := 1) (c₂ := 0) (c₃ := 1) (hStar := fun _ ↦ hStar) (hLim := hStar)
    (tendsto_rpow_eq_zero (by norm_num)) (tendsto_rpow_eq_neg_half_atTop (by norm_num))
    (tendsto_rpow_eq_zero rfl) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

/-- Case 4 (negligible viscosity) ODE reduction as `ω → ∞` (`newscaled_viscosity`). -/
theorem negligibleViscosity_ode_of_tendsto {β tStar : ℝ} {hStar : ℝ → ℝ → ℝ} {hLim : ℝ → ℝ}
    (hode : ∀ᶠ ω in atTop,
      ω ^ (2 * (0 : ℝ) + 1 - 2 * (1 / 2)) *
          derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s) (Ici 0) tStar +
        ω ^ (2 * (0 : ℝ) - (1 / 2)) * β * hStar ω tStar * derivWithin (hStar ω) (Ici 0) tStar +
        ω ^ (0 : ℝ) * hStar ω tStar = 1)
    (hh : Tendsto (fun ω ↦ hStar ω tStar) atTop (𝓝 (hLim tStar)))
    (hd : Tendsto (fun ω ↦ derivWithin (hStar ω) (Ici 0) tStar) atTop
      (𝓝 (derivWithin hLim (Ici 0) tStar)))
    (hdd : Tendsto (fun ω ↦ derivWithin (fun s ↦ hStar ω s * derivWithin (hStar ω) (Ici 0) s)
      (Ici 0) tStar) atTop
      (𝓝 (derivWithin (fun s ↦ hLim s * derivWithin hLim (Ici 0) s) (Ici 0) tStar))) :
    derivWithin (fun s ↦ hLim s * derivWithin hLim (Ici 0) s) (Ici 0) tStar + hLim tStar = 1 := by
  have hlim := tendsto_powerRescaled_lhs (l := atTop) (a := 1 / 2) (b := 0) (β := β)
    (tStar := tStar) (c₁ := 1) (c₂ := 0) (c₃ := 1)
    (tendsto_rpow_eq_zero (by norm_num)) (tendsto_rpow_eq_neg_half_atTop (by norm_num))
    (tendsto_rpow_eq_zero rfl) hh hd hdd
  simpa using tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hode.mono fun _ h ↦ h.symm))

end ModelReduction

section BoOhAsymptotics

private lemma tendsto_dimOmega_nhdsGT_zero_of_bound {ι : Type*} {l : Filter ι}
    {ρ μ g R γ θ : ι → ℝ} {c : ℝ} {B : ι → ℝ} (hc : 0 < c)
    (hρ : ∀ᶠ i in l, 0 < ρ i) (hμ : ∀ᶠ i in l, 0 < μ i) (hg : ∀ᶠ i in l, 0 < g i)
    (hR : ∀ᶠ i in l, 0 < R i) (hγ : ∀ᶠ i in l, 0 < γ i) (hθ : ∀ᶠ i in l, c ≤ Real.cos (θ i))
    (hle : ∀ᶠ i in l, bondNumber (ρ i) (g i) (R i) (γ i) /
      ohnesorgeNumber (ρ i) (μ i) (R i) (γ i) ≤ B i)
    (hB : Tendsto B l (𝓝 0)) :
    Tendsto (fun i ↦ dimOmega (ρ i) (μ i) (g i) (R i) (γ i) (θ i)) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hbound : Tendsto (fun i ↦ (1 / (128 * c)) * (B i) ^ 2) l (𝓝 0) := by
      simpa using (hB.pow 2).const_mul (1 / (128 * c))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [hρ, hμ, hg, hR, hγ, hθ] with i hρi hμi hgi hRi hγi hθi
      exact (dimOmega_pos hρi hμi hgi hRi hγi (hc.trans_le hθi)).le
    · filter_upwards [hρ, hμ, hg, hR, hγ, hθ, hle] with i hρi hμi hgi hRi hγi hθi hlei
      have hBo_pos := bondNumber_pos hρi hgi hRi hγi
      have hOh_pos := ohnesorgeNumber_pos hρi hμi hRi hγi
      rw [omega_eq_bond_div_ohnesorge hρi hμi hgi hRi hγi (hc.trans_le hθi)]
      exact mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith))
        (pow_le_pow_left₀ (by positivity) hlei 2) (by positivity) (by positivity)
  · filter_upwards [hρ, hμ, hg, hR, hγ, hθ] with i hρi hμi hgi hRi hγi hθi
    exact dimOmega_pos hρi hμi hgi hRi hγi (hc.trans_le hθi)

/-- General `Bo → 0⁺` asymptotic regime: `Bo → 0⁺` with `Oh ≥ Oh₀ > 0` and `cos θ ≥ c > 0`
gives `dimOmega → 0⁺`. -/
theorem tendsto_dimOmega_nhdsGT_zero_of_bond {ι : Type*} {l : Filter ι}
    {ρ μ g R γ θ : ι → ℝ} {c Oh₀ : ℝ} (hc : 0 < c) (hOh₀ : 0 < Oh₀)
    (hρ : ∀ᶠ i in l, 0 < ρ i) (hμ : ∀ᶠ i in l, 0 < μ i) (hg : ∀ᶠ i in l, 0 < g i)
    (hR : ∀ᶠ i in l, 0 < R i) (hγ : ∀ᶠ i in l, 0 < γ i) (hθ : ∀ᶠ i in l, c ≤ Real.cos (θ i))
    (hOh : ∀ᶠ i in l, Oh₀ ≤ ohnesorgeNumber (ρ i) (μ i) (R i) (γ i))
    (hBo : Tendsto (fun i ↦ bondNumber (ρ i) (g i) (R i) (γ i)) l (𝓝[>] 0)) :
    Tendsto (fun i ↦ dimOmega (ρ i) (μ i) (g i) (R i) (γ i) (θ i)) l (𝓝[>] 0) :=
  tendsto_dimOmega_nhdsGT_zero_of_bound hc hρ hμ hg hR hγ hθ
    (by filter_upwards [hρ, hg, hR, hγ, hOh] with i hρi hgi hRi hγi hOhi
        exact div_le_div_of_nonneg_left (bondNumber_pos hρi hgi hRi hγi).le hOh₀ hOhi)
    (by simpa using (hBo.mono_right nhdsWithin_le_nhds).div_const Oh₀)

/-- General `Oh → ∞` asymptotic regime: `Oh → ∞` with `Bo ≤ Bo₀` and `cos θ ≥ c > 0`
gives `dimOmega → 0⁺`. -/
theorem tendsto_dimOmega_nhdsGT_zero_of_ohnesorge_atTop {ι : Type*} {l : Filter ι}
    {ρ μ g R γ θ : ι → ℝ} {c Bo₀ : ℝ} (hc : 0 < c)
    (hρ : ∀ᶠ i in l, 0 < ρ i) (hμ : ∀ᶠ i in l, 0 < μ i) (hg : ∀ᶠ i in l, 0 < g i)
    (hR : ∀ᶠ i in l, 0 < R i) (hγ : ∀ᶠ i in l, 0 < γ i) (hθ : ∀ᶠ i in l, c ≤ Real.cos (θ i))
    (hBo : ∀ᶠ i in l, bondNumber (ρ i) (g i) (R i) (γ i) ≤ Bo₀)
    (hOh : Tendsto (fun i ↦ ohnesorgeNumber (ρ i) (μ i) (R i) (γ i)) l atTop) :
    Tendsto (fun i ↦ dimOmega (ρ i) (μ i) (g i) (R i) (γ i) (θ i)) l (𝓝[>] 0) :=
  tendsto_dimOmega_nhdsGT_zero_of_bound hc hρ hμ hg hR hγ hθ
    (B := fun i ↦ Bo₀ / ohnesorgeNumber (ρ i) (μ i) (R i) (γ i))
    (by filter_upwards [hρ, hμ, hR, hγ, hBo] with i hρi hμi hRi hγi hBoi
        exact div_le_div_of_nonneg_right hBoi (ohnesorgeNumber_pos hρi hμi hRi hγi).le)
    (tendsto_const_nhds.div_atTop hOh)

/-- Combined `Bo → 0⁺` and `Oh → ∞` asymptotic regime (`dimOmega → 0⁺`). -/
theorem tendsto_dimOmega_nhdsGT_zero_of_bond_and_ohnesorge {ι : Type*} {l : Filter ι}
    {ρ μ g R γ θ : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hρ : ∀ᶠ i in l, 0 < ρ i) (hμ : ∀ᶠ i in l, 0 < μ i) (hg : ∀ᶠ i in l, 0 < g i)
    (hR : ∀ᶠ i in l, 0 < R i) (hγ : ∀ᶠ i in l, 0 < γ i) (hθ : ∀ᶠ i in l, c ≤ Real.cos (θ i))
    (hBo : Tendsto (fun i ↦ bondNumber (ρ i) (g i) (R i) (γ i)) l (𝓝[>] 0))
    (hOh : Tendsto (fun i ↦ ohnesorgeNumber (ρ i) (μ i) (R i) (γ i)) l atTop) :
    Tendsto (fun i ↦ dimOmega (ρ i) (μ i) (g i) (R i) (γ i) (θ i)) l (𝓝[>] 0) :=
  tendsto_dimOmega_nhdsGT_zero_of_bond hc zero_lt_one hρ hμ hg hR hγ hθ
    (hOh.eventually (eventually_ge_atTop 1)) hBo

/-- General `Oh → 0⁺` asymptotic regime: `Oh → 0⁺` with `Bo ≥ Bo₀ > 0` and `cos θ > 0`
gives `dimOmega → ∞`. -/
theorem tendsto_dimOmega_atTop_of_ohnesorge_nhdsGT_zero {ι : Type*} {l : Filter ι}
    {ρ μ g R γ θ : ι → ℝ} {Bo₀ : ℝ} (hBo₀ : 0 < Bo₀)
    (hρ : ∀ᶠ i in l, 0 < ρ i) (hμ : ∀ᶠ i in l, 0 < μ i) (hg : ∀ᶠ i in l, 0 < g i)
    (hR : ∀ᶠ i in l, 0 < R i) (hγ : ∀ᶠ i in l, 0 < γ i) (hθ : ∀ᶠ i in l, 0 < Real.cos (θ i))
    (hBo : ∀ᶠ i in l, Bo₀ ≤ bondNumber (ρ i) (g i) (R i) (γ i))
    (hOh : Tendsto (fun i ↦ ohnesorgeNumber (ρ i) (μ i) (R i) (γ i)) l (𝓝[>] 0)) :
    Tendsto (fun i ↦ dimOmega (ρ i) (μ i) (g i) (R i) (γ i) (θ i)) l atTop := by
  have hdiv : Tendsto (fun i ↦ Bo₀ / ohnesorgeNumber (ρ i) (μ i) (R i) (γ i)) l atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hBo₀ (tendsto_inv_nhdsGT_zero.comp hOh)
  have hbound := Tendsto.const_mul_atTop (r := (1 / 128 : ℝ)) (by norm_num)
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hdiv)
  refine tendsto_atTop_mono' l ?_ hbound
  filter_upwards [hρ, hμ, hg, hR, hγ, hθ, hBo] with i hρi hμi hgi hRi hγi hθi hBoi
  have hOh_pos := ohnesorgeNumber_pos hρi hμi hRi hγi
  rw [omega_eq_bond_div_ohnesorge hρi hμi hgi hRi hγi hθi]
  have hcoeff : (1 / 128 : ℝ) ≤ 1 / (128 * Real.cos (θ i)) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]; linarith [Real.cos_le_one (θ i)]
  exact mul_le_mul hcoeff
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hBoi hOh_pos.le) 2)
    (sq_nonneg _) (by positivity)

/-- Concrete `Bo → 0⁺` specialization via `g → 0⁺` with fixed `(ρ, μ, R, γ, θ)`. -/
theorem tendsto_dimOmega_nhdsGT_zero_g {ρ μ R γ θ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hR : 0 < R)
    (hγ : 0 < γ) (hθ : 0 < Real.cos θ) :
    Tendsto (fun g ↦ dimOmega ρ μ g R γ θ) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_dimOmega_nhdsGT_zero_of_bond hθ (ohnesorgeNumber_pos hρ hμ hR hγ)
    (Eventually.of_forall fun _ ↦ hρ) (Eventually.of_forall fun _ ↦ hμ) self_mem_nhdsWithin
    (Eventually.of_forall fun _ ↦ hR) (Eventually.of_forall fun _ ↦ hγ)
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ le_rfl)
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [bondNumber_def] using
        (((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun g : ℝ ↦ g) (𝓝[>] 0) (𝓝 0)).const_mul ρ).mul_const (R ^ 2)).div_const γ)
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hg_pos ↦ bondNumber_pos hρ hg_pos hR hγ))

/-- Concrete `Oh → ∞` specialization via `μ → ∞` with fixed `(ρ, g, R, γ, θ)`. -/
theorem tendsto_dimOmega_nhdsGT_zero_mu_atTop {ρ g R γ θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g)
    (hR : 0 < R) (hγ : 0 < γ) (hθ : 0 < Real.cos θ) :
    Tendsto (fun μ ↦ dimOmega ρ μ g R γ θ) atTop (𝓝[>] 0) :=
  tendsto_dimOmega_nhdsGT_zero_of_ohnesorge_atTop hθ (Eventually.of_forall fun _ ↦ hρ)
    (eventually_gt_atTop 0) (Eventually.of_forall fun _ ↦ hg) (Eventually.of_forall fun _ ↦ hR)
    (Eventually.of_forall fun _ ↦ hγ) (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (by have hsqrt_pos : 0 < Real.sqrt (R * ρ * γ) := Real.sqrt_pos.mpr (by positivity)
        simpa [ohnesorgeNumber_def, div_eq_mul_inv] using
          Tendsto.atTop_mul_const (inv_pos.mpr hsqrt_pos) tendsto_id)

/-- Concrete `Oh → 0⁺` specialization via `μ → 0⁺` with fixed `(ρ, g, R, γ, θ)`. -/
theorem tendsto_dimOmega_atTop_mu_nhdsGT_zero {ρ g R γ θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g)
    (hR : 0 < R) (hγ : 0 < γ) (hθ : 0 < Real.cos θ) :
    Tendsto (fun μ ↦ dimOmega ρ μ g R γ θ) (𝓝[>] 0) atTop :=
  tendsto_dimOmega_atTop_of_ohnesorge_nhdsGT_zero (bondNumber_pos hρ hg hR hγ)
    (Eventually.of_forall fun _ ↦ hρ) self_mem_nhdsWithin (Eventually.of_forall fun _ ↦ hg)
    (Eventually.of_forall fun _ ↦ hR) (Eventually.of_forall fun _ ↦ hγ)
    (Eventually.of_forall fun _ ↦ hθ) (Eventually.of_forall fun _ ↦ le_rfl)
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [ohnesorgeNumber_def] using
        (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] 0) (𝓝 0)).div_const (Real.sqrt (R * ρ * γ)))
      (Filter.Eventually.mono self_mem_nhdsWithin
        fun _ hμ_pos ↦ ohnesorgeNumber_pos hρ hμ_pos hR hγ))

end BoOhAsymptotics

/-! ### 3. Quadratic-to-Semilinear Transformation and `α = 0` Boundary Analysis -/

section TransformationAndEquivalence

/-- Forward transformation (`lema::transformisana_jednacina`): for any `α ≥ 0`, if `H` solves
`IsDimensionlessWashburnSol ω β α H`, then `u(s) = H(√ω s)^2 / 2` solves
`IsTransformedWashburnSol ω β α u`. -/
theorem isTransformedWashburnSol_of_isDimensionlessWashburnSol {ω β α : ℝ} {H : ℝ → ℝ}
    (hH : IsDimensionlessWashburnSol ω β α H) :
    IsTransformedWashburnSol ω β α (fun s ↦ H (Real.sqrt ω * s) ^ 2 / 2) := by
  rcases hH with ⟨hω, hβ, hα, hHnn, hHc2, hH0, hH'0, hode⟩
  have hsqω := Real.sqrt_pos.mpr hω
  let g : ℝ → ℝ := fun s ↦ H (Real.sqrt ω * s)
  let u : ℝ → ℝ := fun s ↦ H (Real.sqrt ω * s) ^ 2 / 2
  have hg_eq : ∀ s ∈ Ici 0, g s = 1 * H (Real.sqrt ω * s) := fun _ _ ↦ (one_mul _).symm
  have hgc2 := contDiffOn_Ici_scale_mul hsqω hHc2 hg_eq
  have hu'_eq : ∀ s ∈ Ici 0, derivWithin u (Ici 0) s =
      Real.sqrt ω * (H (Real.sqrt ω * s) * derivWithin H (Ici 0) (Real.sqrt ω * s)) := by
    intro s hs; obtain ⟨hdg, _, _⟩ := contDiffOn_Ici_two_derivWithin hgc2
    have hdu : HasDerivWithinAt u ((2 * g s ^ (2 - 1) * derivWithin g (Ici 0) s) / 2) (Ici 0) s :=
      ((hdg s hs).hasDerivWithinAt.pow 2).div_const 2
    have hg' := derivWithin_Ici_scale_mul hsqω hHc2 hg_eq hs; rw [one_mul] at hg'
    rw [hdu.derivWithin (uniqueDiffOn_Ici 0 s hs), hg']; dsimp [g]; ring
  refine ⟨hω, hβ, hα, fun _ _ ↦ by positivity, (hgc2.pow 2).div_const 2, ?_, ?_, fun s hs ↦ ?_⟩
  · dsimp [u]; rw [mul_zero, hH0]
  · rw [hu'_eq 0 (mem_Ici.mpr le_rfl), mul_zero, hH'0, mul_zero, mul_zero]
  · obtain ⟨_, _, hF_diff⟩ := contDiffOn_Ici_two_derivWithin hHc2
    have hss : Real.sqrt ω * s ∈ Ici 0 := mul_nonneg hsqω.le hs
    have hcomp : DifferentiableWithinAt ℝ
        (fun r ↦ H (Real.sqrt ω * r) * derivWithin H (Ici 0) (Real.sqrt ω * r)) (Ici 0) s :=
      (hF_diff _ hss).comp s (by fun_prop) (fun _ hr ↦ mul_nonneg hsqω.le (mem_Ici.mp hr))
    have hu'' : derivWithin (derivWithin u (Ici 0)) (Ici 0) s =
        ω * derivWithin (fun T ↦ H T * derivWithin H (Ici 0) T) (Ici 0) (Real.sqrt ω * s) := by
      rw [derivWithin_congr (fun r hr ↦ hu'_eq r hr) (hu'_eq s hs),
        (hcomp.hasDerivWithinAt.const_mul (Real.sqrt ω)).derivWithin (uniqueDiffOn_Ici 0 s hs),
        derivWithin_Ici_comp_scale hsqω hF_diff hs, ← mul_assoc, Real.mul_self_sqrt hω.le]
    have hsqrt_u : Real.sqrt (2 * u s) = H (Real.sqrt ω * s) := by
      dsimp [u]; rw [show 2 * (H (Real.sqrt ω * s) ^ 2 / 2) = H (Real.sqrt ω * s) ^ 2 by ring,
        Real.sqrt_sq (hHnn (Real.sqrt ω * s) hss)]
    rw [hu'', hu'_eq s hs, hsqrt_u, show (β / Real.sqrt ω) *
        (Real.sqrt ω * (H (Real.sqrt ω * s) * derivWithin H (Ici 0) (Real.sqrt ω * s))) =
        β * H (Real.sqrt ω * s) * derivWithin H (Ici 0) (Real.sqrt ω * s) by
      field_simp [hsqω.ne']]
    exact hode (Real.sqrt ω * s) hss

/-- Inverse transformation (`lema::transformisana_jednacina`): if `u` solves
`IsTransformedWashburnSol ω β α u` and is strictly positive on `[0, ∞)`, then
`H(T) = √(2 u(T / √ω))` solves `IsDimensionlessWashburnSol ω β α H`. -/
theorem isDimensionlessWashburnSol_of_isTransformedWashburnSol {ω β α : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSol ω β α u) (hpos : ∀ s ∈ Ici 0, 0 < u s) :
    IsDimensionlessWashburnSol ω β α (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω))) := by
  rcases hu with ⟨hω, hβ, hα, _, huc2, hu0, hu'0, hode⟩
  have hsqω := Real.sqrt_pos.mpr hω; have hinvω : 0 < (Real.sqrt ω)⁻¹ := inv_pos.mpr hsqω
  set g : ℝ → ℝ := fun T ↦ 2 * u (T / Real.sqrt ω)
  set H : ℝ → ℝ := fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω))
  have hg_eq : ∀ T ∈ Ici 0, g T = 2 * u ((Real.sqrt ω)⁻¹ * T) := fun _ _ ↦ by
    dsimp [g]; rw [inv_mul_eq_div]
  have hgc2 := contDiffOn_Ici_scale_mul hinvω huc2 hg_eq
  have hg_pos : ∀ T ∈ Ici 0, 0 < g T := fun T hT ↦
    mul_pos two_pos (hpos (T / Real.sqrt ω) (div_nonneg hT hsqω.le))
  have hH_pos : ∀ T ∈ Ici 0, 0 < H T := fun T hT ↦ Real.sqrt_pos.mpr (hg_pos T hT)
  have hprod_eq : ∀ T ∈ Ici 0, H T * derivWithin H (Ici 0) T =
      (Real.sqrt ω)⁻¹ * derivWithin u (Ici 0) (T / Real.sqrt ω) := by
    intro T hT; obtain ⟨hdg, _, _⟩ := contDiffOn_Ici_two_derivWithin hgc2
    have hdH := (hdg T hT).hasDerivWithinAt.sqrt (hg_pos T hT).ne'
    have hg' := derivWithin_Ici_scale_mul hinvω huc2 hg_eq hT
    have hH' : derivWithin H (Ici 0) T =
        ((Real.sqrt ω)⁻¹ * derivWithin u (Ici 0) (T / Real.sqrt ω)) / H T := by
      rw [hdH.derivWithin (uniqueDiffOn_Ici 0 T hT), hg', inv_mul_eq_div]
      change (2 * (Real.sqrt ω)⁻¹ * derivWithin u (Ici 0) (T / Real.sqrt ω)) / (2 * H T) = _
      field_simp [(hH_pos T hT).ne']
    rw [hH', mul_div_cancel₀ _ (hH_pos T hT).ne']
  refine ⟨hω, hβ, hα, fun _ _ ↦ Real.sqrt_nonneg _,
    hgc2.sqrt fun T hT ↦ (hg_pos T hT).ne', ?_, ?_, fun T hT ↦ ?_⟩
  · dsimp [H]; rw [zero_div, hu0, show (2 : ℝ) * (α ^ 2 / 2) = α ^ 2 by ring, Real.sqrt_sq hα]
  · have hp0 := hprod_eq 0 (mem_Ici.mpr le_rfl); rw [zero_div, hu'0, mul_zero] at hp0
    exact (mul_eq_zero.mp hp0).resolve_left (hH_pos 0 (mem_Ici.mpr le_rfl)).ne'
  · obtain ⟨_, hdu', _⟩ := contDiffOn_Ici_two_derivWithin huc2
    have heq_prod : EqOn (fun S ↦ H S * derivWithin H (Ici 0) S)
        (fun S ↦ (Real.sqrt ω)⁻¹ * derivWithin u (Ici 0) ((Real.sqrt ω)⁻¹ * S)) (Ici 0) :=
      fun S hS ↦ by dsimp only; rw [hprod_eq S hS, div_eq_inv_mul]
    have hcomp : DifferentiableWithinAt ℝ
        (fun S ↦ derivWithin u (Ici 0) ((Real.sqrt ω)⁻¹ * S)) (Ici 0) T :=
      (hdu' _ (by rw [inv_mul_eq_div]; exact div_nonneg hT hsqω.le)).comp T (by fun_prop)
        (fun _ hS ↦ mul_nonneg hinvω.le (mem_Ici.mp hS))
    have hd2 : derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) T =
        ω⁻¹ * derivWithin (derivWithin u (Ici 0)) (Ici 0) (T / Real.sqrt ω) := by
      rw [derivWithin_congr heq_prod (heq_prod hT),
        (hcomp.hasDerivWithinAt.const_mul (Real.sqrt ω)⁻¹).derivWithin (uniqueDiffOn_Ici 0 T hT),
        derivWithin_Ici_comp_scale hinvω hdu' hT, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hω.le, div_eq_inv_mul, inv_mul_eq_div]
    rw [hd2, mul_assoc, hprod_eq T hT,
      show ω * (ω⁻¹ * derivWithin (derivWithin u (Ici 0)) (Ici 0) (T / Real.sqrt ω)) =
        derivWithin (derivWithin u (Ici 0)) (Ici 0) (T / Real.sqrt ω) by field_simp [hω.ne'],
      show β * ((Real.sqrt ω)⁻¹ * derivWithin u (Ici 0) (T / Real.sqrt ω)) =
        (β / Real.sqrt ω) * derivWithin u (Ici 0) (T / Real.sqrt ω) by ring]
    exact hode (T / Real.sqrt ω) (div_nonneg hT hsqω.le)

/-- Strict positivity on `[0, ∞)` of any global transformed solution with `α ∈ (0, 3 / 2]`. -/
theorem pos_of_isTransformedWashburnSol_of_mem_Ioc {ω β α : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSol ω β α u) (hα : α ∈ Ioc 0 (3 / 2)) :
    ∀ s ∈ Ici 0, 0 < u s := fun s hs ↦
  pos_of_mem_Icc_of_isTransformedWashburnSolOn
    (hu.toOn (S := s + 1) (by linarith [mem_Ici.mp hs])) hα.1 hα.2 ⟨hs, by linarith⟩

/-- For `α ∈ (0, 3 / 2]`, any `IsTransformedWashburnSol ω β α u` yields a dimensionless Washburn
solution via `H(T) = √(2 u(T / √ω))`. -/
theorem isDimensionlessWashburnSol_of_isTransformedWashburnSol_of_alpha_pos {ω β α : ℝ}
    {u : ℝ → ℝ} (hu : IsTransformedWashburnSol ω β α u) (hα : α ∈ Ioc 0 (3 / 2)) :
    IsDimensionlessWashburnSol ω β α (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω))) :=
  isDimensionlessWashburnSol_of_isTransformedWashburnSol hu
    (pos_of_isTransformedWashburnSol_of_mem_Ioc hu hα)

/-- Round-trip identity on `[0, ∞)` recovering `H` from `u(s) = H(√ω s)^2 / 2`. -/
theorem roundTrip_transformed_of_dimensionless {ω : ℝ} (hω : 0 < ω) {H : ℝ → ℝ}
    (hnonneg : ∀ T ∈ Ici 0, 0 ≤ H T) {T : ℝ} (hT : T ∈ Ici 0) :
    Real.sqrt (2 * (H (Real.sqrt ω * (T / Real.sqrt ω)) ^ 2 / 2)) = H T := by
  have hsqω := (Real.sqrt_pos.mpr hω).ne'
  rw [mul_div_cancel₀ _ hsqω, show 2 * (H T ^ 2 / 2) = H T ^ 2 by ring, Real.sqrt_sq (hnonneg T hT)]

/-- Round-trip identity on `[0, ∞)` recovering `u` from `H(T) = √(2 u(T / √ω))`. -/
theorem roundTrip_dimensionless_of_transformed {ω : ℝ} (hω : 0 < ω) {u : ℝ → ℝ}
    (hnonneg : ∀ s ∈ Ici 0, 0 ≤ u s) {s : ℝ} (hs : s ∈ Ici 0) :
    Real.sqrt (2 * u ((Real.sqrt ω * s) / Real.sqrt ω)) ^ 2 / 2 = u s := by
  have hsqω := (Real.sqrt_pos.mpr hω).ne'
  rw [mul_div_cancel_left₀ _ hsqω, Real.sq_sqrt (mul_nonneg zero_le_two (hnonneg s hs))]; ring

/-- Bidirectional equivalence between `IsDimensionlessWashburnSol ω β α H` and
`IsTransformedWashburnSol ω β α (fun s ↦ H(√ω s)^2 / 2)` for `α ∈ (0, 3 / 2]` and nonnegative
`H` (`lema::transformisana_jednacina`). -/
theorem isDimensionlessWashburnSol_iff_isTransformedWashburnSol_of_mem_Ioc {ω β α : ℝ}
    {H : ℝ → ℝ} (hα : α ∈ Ioc 0 (3 / 2)) (hnonneg : ∀ T ∈ Ici 0, 0 ≤ H T) :
    IsDimensionlessWashburnSol ω β α H ↔
      IsTransformedWashburnSol ω β α (fun s ↦ H (Real.sqrt ω * s) ^ 2 / 2) := by
  refine ⟨isTransformedWashburnSol_of_isDimensionlessWashburnSol, fun hu ↦ ?_⟩
  exact (isDimensionlessWashburnSol_congr
    (fun _ hT ↦ roundTrip_transformed_of_dimensionless hu.1 hnonneg hT)).mp
    (isDimensionlessWashburnSol_of_isTransformedWashburnSol_of_alpha_pos hu hα)

/-- Bidirectional equivalence between `IsTransformedWashburnSol ω β α u` and
`IsDimensionlessWashburnSol ω β α (fun T ↦ √(2 u(T / √ω)))` for `α ∈ (0, 3 / 2]` and
nonnegative `u` (`lema::transformisana_jednacina`). -/
theorem isTransformedWashburnSol_iff_isDimensionlessWashburnSol_of_mem_Ioc {ω β α : ℝ}
    {u : ℝ → ℝ} (hα : α ∈ Ioc 0 (3 / 2)) (hnonneg : ∀ s ∈ Ici 0, 0 ≤ u s) :
    IsTransformedWashburnSol ω β α u ↔
      IsDimensionlessWashburnSol ω β α (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω))) := by
  refine ⟨fun hu ↦ isDimensionlessWashburnSol_of_isTransformedWashburnSol_of_alpha_pos hu hα,
    fun hH ↦ ?_⟩
  have htr := isTransformedWashburnSol_of_isDimensionlessWashburnSol hH
  have hcongr : EqOn (fun s ↦ Real.sqrt (2 * u ((Real.sqrt ω * s) / Real.sqrt ω)) ^ 2 / 2) u
      (Ici 0) := fun s hs ↦ roundTrip_dimensionless_of_transformed hH.1 hnonneg hs
  rcases htr with ⟨hω, hβ, hα0, _, hc2, hu0, hu'0, hode⟩
  have hd1 : EqOn
      (derivWithin (fun s ↦ Real.sqrt (2 * u ((Real.sqrt ω * s) / Real.sqrt ω)) ^ 2 / 2) (Ici 0))
      (derivWithin u (Ici 0)) (Ici 0) := fun _ hs ↦ derivWithin_congr hcongr (hcongr hs)
  have hd2 : EqOn
      (derivWithin (derivWithin
        (fun s ↦ Real.sqrt (2 * u ((Real.sqrt ω * s) / Real.sqrt ω)) ^ 2 / 2) (Ici 0)) (Ici 0))
      (derivWithin (derivWithin u (Ici 0)) (Ici 0)) (Ici 0) :=
    fun _ hs ↦ derivWithin_congr hd1 (hd1 hs)
  have h0 : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  exact ⟨hω, hβ, hα0, hnonneg, hc2.congr (fun s hs ↦ (hcongr hs).symm), (hcongr h0) ▸ hu0,
    (hd1 h0) ▸ hu'0, fun s hs ↦ by rw [← hd2 hs, ← hd1 hs, ← hcongr hs]; exact hode s hs⟩

end TransformationAndEquivalence

section AlphaZeroCounterexamples

/-- At `T = 0`, any `H ∈ C^2([0, ∞))` satisfying `H(0) = 0` and `H'(0) = 0` makes the entire
left-hand side of the dimensionless Washburn ODE vanish, contradicting `= 1`. -/
theorem dimensionlessWashburn_ode_at_zero_eq_zero (ω β : ℝ) {H : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 H (Ici 0)) (h0 : H 0 = 0) (h'0 : derivWithin H (Ici 0) 0 = 0) :
    ω * derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) 0 +
      β * H 0 * derivWithin H (Ici 0) 0 + H 0 = 0 := by
  rw [dimensionlessWashburn_ode_expanded hc2 (mem_Ici.mpr le_rfl), h0, h'0]; ring

/-- Nonexistence of `C^2([0, ∞))` dimensionless Washburn solutions with homogeneous initial height
`α = 0`. -/
theorem not_exists_isDimensionlessWashburnSol_zero (ω β : ℝ) :
    ¬ ∃ H : ℝ → ℝ, IsDimensionlessWashburnSol ω β 0 H := by
  rintro ⟨H, _, _, _, _, hc2, h0, h'0, hode⟩
  have hAt0 := hode 0 (mem_Ici.mpr le_rfl)
  rw [dimensionlessWashburn_ode_at_zero_eq_zero ω β hc2 h0 h'0] at hAt0; norm_num at hAt0

/-- At `α = 0`, the inverse map `H(T) = √(2 u(T / √ω))` vanishes at `T = 0`. -/
theorem inverse_zero_at_zero {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) :
    Real.sqrt (2 * u (0 / Real.sqrt ω)) = 0 := by
  rw [zero_div, hu.2.2.2.2.2.2.1]; norm_num

private lemma interval_bound_of_hasDerivWithinAt {s : ℝ} (hs : 0 ≤ s)
    (A A' B B' : ℝ → ℝ) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 s)) (hA_cont : ContinuousOn A (Icc 0 s))
    (hB_cont : ContinuousOn B (Icc 0 s)) (hf0 : f 0 = 0) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hf : ∀ t ∈ Icc 0 s, HasDerivWithinAt f (f' t) (Icc 0 s) t)
    (hA : ∀ t ∈ Icc 0 s, HasDerivWithinAt A (A' t) (Icc 0 s) t)
    (hB : ∀ t ∈ Icc 0 s, HasDerivWithinAt B (B' t) (Icc 0 s) t)
    (hle : ∀ t ∈ Icc 0 s, A' t ≤ f' t ∧ f' t ≤ B' t) :
    ∀ t ∈ Icc 0 s, A t ≤ f t ∧ f t ≤ B t := by
  have hmono_l := monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ f' t - A' t)
    (convex_Icc 0 s) (hf_cont.sub hA_cont)
    (fun t ht ↦ ((hf t (interior_subset ht)).sub (hA t (interior_subset ht))).mono interior_subset)
    fun t ht ↦ sub_nonneg.mpr (hle t (interior_subset ht)).1
  have hmono_u := monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ B' t - f' t)
    (convex_Icc 0 s) (hB_cont.sub hf_cont)
    (fun t ht ↦ ((hB t (interior_subset ht)).sub (hf t (interior_subset ht))).mono interior_subset)
    fun t ht ↦ sub_nonneg.mpr (hle t (interior_subset ht)).2
  intro t ht
  have hl := hmono_l ⟨le_rfl, hs⟩ ht ht.1; have hu := hmono_u ⟨le_rfl, hs⟩ ht ht.1
  change f 0 - A 0 ≤ f t - A t at hl; change B 0 - f 0 ≤ B t - f t at hu
  rw [hf0, hA0, sub_zero] at hl; rw [hB0, hf0, sub_zero] at hu
  exact ⟨by linarith, by linarith⟩

/-- On any `α = 0` local transformed solution `IsTransformedWashburnSolOn ω β 0 S u`, the inverse
profile `H(T) = √(2 u(T / √ω))` has right-hand slope limit `H(T) / T → 1 / √ω` as `T → 0⁺`. -/
theorem tendsto_inverse_zero_div {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) :
    Tendsto (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω)) / T) (𝓝[>] 0)
      (𝓝 (1 / Real.sqrt ω)) := by
  have hS := hu.1; have hω := hu.2.1; have hsqω := Real.sqrt_pos.mpr hω
  let u' := derivWithin u (Icc 0 S); let u'' := derivWithin u' (Icc 0 S)
  have hu0 : u 0 = 0 := by simpa using hu.2.2.2.2.2.2.1
  have hu'0 : u' 0 = 0 := hu.2.2.2.2.2.2.2.1
  have h0_mem : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hu''0 : u'' 0 = 1 := by
    have hode0 := hu.2.2.2.2.2.2.2.2 0 h0_mem
    change u'' 0 + (β / Real.sqrt ω) * u' 0 + Real.sqrt (2 * u 0) = 1 at hode0
    rw [hu0, hu'0] at hode0; simpa using hode0
  have hu'_c1 : ContDiffOn ℝ 1 u' (Icc 0 S) :=
    hu.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hS) (by norm_num)
  have hu''_cont : ContinuousOn u'' (Icc 0 S) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hS)).mp hu'_c1).2
  have hquot : Tendsto (fun s : ℝ ↦ 2 * u s / s ^ 2) (𝓝[>] 0) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hu''_cont 0 h0_mem)
      (ε / 2) (half_pos hε)
    refine ⟨min δ S, lt_min hδ_pos hS, fun s hs_pos hs_dist ↦ ?_⟩
    have hs0 : 0 < s := mem_Ioi.mp hs_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hs_dist
    have hsub : Icc 0 s ⊆ Icc 0 S :=
      Icc_subset_Icc_right (lt_of_lt_of_le hs_dist (min_le_right _ _)).le
    have hu'_bd := interval_bound_of_hasDerivWithinAt hs0.le
      (fun t ↦ (1 - ε / 2) * t) (fun _ ↦ 1 - ε / 2) (fun t ↦ (1 + ε / 2) * t) (fun _ ↦ 1 + ε / 2)
      (hu'_c1.continuousOn.mono hsub) (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) hu'0 (mul_zero _) (mul_zero _)
      (fun t ht ↦ (hu.hasDerivWithinAt_second (hsub ht)).mono hsub)
      (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul (1 - ε / 2)).hasDerivWithinAt)
      (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul (1 + ε / 2)).hasDerivWithinAt)
      fun t ht ↦ by
        have hdist := hδ (hsub ht) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact lt_of_le_of_lt ht.2 (lt_of_lt_of_le hs_dist (min_le_left _ _)))
        rw [hu''0, Real.dist_eq, abs_lt] at hdist; exact ⟨by linarith, by linarith⟩
    have hu_bd := interval_bound_of_hasDerivWithinAt hs0.le
      (fun t ↦ (1 - ε / 2) * t ^ 2 / 2) (fun t ↦ (1 - ε / 2) * t)
      (fun t ↦ (1 + ε / 2) * t ^ 2 / 2) (fun t ↦ (1 + ε / 2) * t)
      (hu.2.2.2.2.2.1.continuousOn.mono hsub) (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) hu0 (by ring) (by ring)
      (fun t ht ↦ (hu.hasDerivWithinAt_first (hsub ht)).mono hsub)
      (fun t _ ↦ by simpa [mul_div_assoc] using
        (((hasDerivAt_pow 2 t).const_mul (1 - ε / 2)).div_const 2).hasDerivWithinAt)
      (fun t _ ↦ by simpa [mul_div_assoc] using
        (((hasDerivAt_pow 2 t).const_mul (1 + ε / 2)).div_const 2).hasDerivWithinAt)
      hu'_bd s ⟨hs0.le, le_rfl⟩
    have h1 : 1 - ε / 2 ≤ 2 * u s / s ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hs0)]; linarith [hu_bd.1]
    have h2 : 2 * u s / s ^ 2 ≤ 1 + ε / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hs0)]; linarith [hu_bd.2]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hdiv : Tendsto (fun T : ℝ ↦ T / Real.sqrt ω) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun T : ℝ ↦ T) (𝓝[>] 0) (𝓝 0)).div_const (Real.sqrt ω))
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hT ↦ div_pos (mem_Ioi.mp hT) hsqω)
  have hsqrt :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp ((hquot.comp hdiv).mul_const (1 / ω))
  rw [show Real.sqrt (1 * (1 / ω)) = 1 / Real.sqrt ω by
    rw [one_mul, Real.sqrt_div zero_le_one, Real.sqrt_one]] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT_pos : 0 < T := mem_Ioi.mp hT
  dsimp only [Function.comp_def]
  rw [show (2 * u (T / Real.sqrt ω) / (T / Real.sqrt ω) ^ 2) * (1 / ω) =
      2 * u (T / Real.sqrt ω) / T ^ 2 by
    rw [div_pow, Real.sq_sqrt hω.le]; field_simp [hω.ne', hT_pos.ne']]
  rw [Real.sqrt_div' _ (sq_nonneg T), Real.sqrt_sq hT_pos.le]

/-- On any `α = 0` local transformed solution `IsTransformedWashburnSolOn ω β 0 S u`, the inverse
profile `H(T) = √(2 u(T / √ω))` has right-hand derivative `1 / √ω` on `[0, ∞)` at `T = 0`. -/
theorem hasDerivWithinAt_inverse_zero {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) :
    HasDerivWithinAt (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω)))
      (1 / Real.sqrt ω) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]]
  refine (tendsto_inverse_zero_div hu).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T _
  rw [slope_def_field, sub_zero, inverse_zero_at_zero hu, sub_zero]

/-- On any `α = 0` local transformed solution `IsTransformedWashburnSolOn ω β 0 S u`,
`derivWithin (fun T ↦ √(2 u(T / √ω))) (Ici 0) 0 = 1 / √ω`. -/
theorem derivWithin_inverse_zero_eq {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) :
    derivWithin (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω))) (Ici 0) 0 = 1 / Real.sqrt ω :=
  (hasDerivWithinAt_inverse_zero hu).derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))

/-- On any `α = 0` local transformed solution `IsTransformedWashburnSolOn ω β 0 S u`,
`derivWithin (fun T ↦ √(2 u(T / √ω))) (Ici 0) 0 ≠ 0`. -/
theorem derivWithin_inverse_zero_ne_zero {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) :
    derivWithin (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω))) (Ici 0) 0 ≠ 0 := by
  rw [derivWithin_inverse_zero_eq hu]; have hω := hu.2.1; positivity

/-- On any `α = 0` local transformed solution `IsTransformedWashburnSolOn ω β 0 S u`, the inverse
profile does not have derivative `0` on `[0, ∞)` at `T = 0`. -/
theorem not_hasDerivWithinAt_inverse_zero_zero {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) :
    ¬ HasDerivWithinAt (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt ω))) 0 (Ici 0) 0 := fun h0 ↦
  derivWithin_inverse_zero_ne_zero hu (h0.derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl)))

/-- Concrete `α = 0` counterexample built from `exists_isTransformedWashburnSolOn` at
`(ω, β, α, S) = (1, 1, 0, 1)`: the transformed problem admits a genuine nonnegative `C²`
solution `u` on `[0, 1]`, yet `H(T) = √(2 u(T))` satisfies `H(0) = 0`, `H(T) / T → 1`,
`derivWithin H (Ici 0) 0 = 1 ≠ 0`, and fails `IsDimensionlessWashburnSol 1 1 0 H`. -/
theorem exists_isTransformedWashburnSolOn_zero_inverse_not_sol :
    ∃ u H : ℝ → ℝ,
      IsTransformedWashburnSolOn 1 1 0 1 u ∧
        H = (fun T ↦ Real.sqrt (2 * u (T / Real.sqrt 1))) ∧
        H 0 = 0 ∧ Tendsto (fun T ↦ H T / T) (𝓝[>] 0) (𝓝 1) ∧
        derivWithin H (Ici 0) 0 = 1 ∧ ¬ HasDerivWithinAt H 0 (Ici 0) 0 ∧
        ¬ IsDimensionlessWashburnSol 1 1 0 H := by
  obtain ⟨u, hu⟩ := exists_isTransformedWashburnSolOn (ω := 1) (β := 1) (α := 0) (S := 1)
    zero_lt_one zero_lt_one zero_lt_one le_rfl (by norm_num)
  refine ⟨u, fun T ↦ Real.sqrt (2 * u (T / Real.sqrt 1)), hu, rfl,
    inverse_zero_at_zero hu, ?_, ?_, not_hasDerivWithinAt_inverse_zero_zero hu, ?_⟩
  · simpa using tendsto_inverse_zero_div hu
  · simpa using derivWithin_inverse_zero_eq hu
  · intro hsol; exact not_exists_isDimensionlessWashburnSol_zero 1 1 ⟨_, hsol⟩

end AlphaZeroCounterexamples

end CapillaryRiseWithSlip
