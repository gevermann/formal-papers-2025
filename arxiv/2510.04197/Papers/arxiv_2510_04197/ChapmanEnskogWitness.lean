module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogEuler
public import Papers.arxiv_2510_04197.ChapmanEnskogNSF
public import Papers.arxiv_2510_04197.ChapmanEnskogOrders
public import Papers.arxiv_2510_04197.ChapmanEnskogTransport
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_04197.MaxwellianMoments

/-!
# Chapman--Enskog Non-Vacuity Witnesses

Non-degenerate intended-domain witnesses establishing joint satisfiability and non-vanishing
fluxes/moments for the continuous Chapman--Enskog hierarchy of `arXiv:2510.04197v2`
(Section 2.2, `_main.tex:632-711`; Appendix B, `_main.tex:1782-2384`):

- `ce_nsf_nonvacuous_witness`: explicit 2D compressible flow satisfying `IsCESpacetimeC2`,
  `SatisfiesEulerOrder1`, `SatisfiesNSFOrder2`, and the hypotheses and conclusion of
  `ce_truncated_nsf_system` (`_main.tex:632-647, 2369-2384`) for arbitrary `(Pr, ε)` with
  non-vanishing `nsStressTensor`, `fourierHeatFlux`, `viscousHeatingVec`, and `nsfEnergyFlux`.
- `ce_solvability_nonvacuous_witness`: explicit smooth kinetic perturbations `(fK, gK, fStarK,
  gStarK)` on `EuclideanSpace ℝ (Fin 2)` satisfying integrability and `HasCESolvabilityK`
  (`_main.tex:1782-1887`) for both energy splits (`I` and `II`) and both non-unit Prandtl regimes
  (`Pr = 1/2 < 1` and `Pr = 2 > 1`) with non-zero off-diagonal stress and energy flux.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Hydrodynamic NSF non-vacuity witness -/

private noncomputable def coord1Proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma coord1Proj_single (α : Fin 2) :
    coord1Proj (EuclideanSpace.single α (1 : ℝ)) = if α = 1 then 1 else 0 := by
  fin_cases α <;> simp [coord1Proj, PiLp.proj_apply]

private lemma hasFDerivAt_comp_coord1 {G : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hG : HasDerivAt G g' (x 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ G (y 1)) (g' • coord1Proj) x :=
  hG.comp_hasFDerivAt x (coord1Proj.hasFDerivAt)

private lemma differentiableAt_const_on_open_coord1 (x₀ : EuclideanSpace ℝ (Fin 2))
    (hx₀ : 2 + x₀ 1 ≠ 0) {F : EuclideanSpace ℝ (Fin 2) → ℝ} (c : ℝ)
    (hF : ∀ y, 2 + y 1 ≠ 0 → F y = c) :
    DifferentiableAt ℝ F x₀ := by
  have hne : ∀ᶠ y in 𝓝 x₀, 2 + y 1 ≠ 0 :=
    (isOpen_ne.preimage (continuous_const.add coord1Proj.continuous)).mem_nhds hx₀
  exact (differentiableAt_const c).congr_of_eventuallyEq (hne.mono fun y hy ↦ hF y hy)

private lemma dxCoord_const_on_open_coord1 (x₀ : EuclideanSpace ℝ (Fin 2))
    (hx₀ : 2 + x₀ 1 ≠ 0) {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (t₁ t₂ c : ℝ)
    (hF : ∀ y, 2 + y 1 ≠ 0 → F (t₁, t₂, y) = c) (α : Fin 2) :
    dxCoord α F t₁ t₂ x₀ = 0 := by
  have hne : ∀ᶠ y in 𝓝 x₀, 2 + y 1 ≠ 0 :=
    (isOpen_ne.preimage (continuous_const.add coord1Proj.continuous)).mem_nhds hx₀
  have heq : (fun y ↦ F (t₁, t₂, y)) =ᶠ[𝓝 x₀] fun _ ↦ c := hne.mono fun y hy ↦ hF y hy
  rw [dxCoord_apply, heq.fderiv_eq, fderiv_const_apply, zero_apply]

private lemma dxCoord_comp_coord1 {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ} {g' : ℝ}
    (hF : ∀ y, F (t₁, t₂, y) = G (y 1)) (hG : HasDerivAt G g' (x 1)) (α : Fin 2) :
    dxCoord α F t₁ t₂ x = if α = 1 then g' else 0 := by
  rw [dxCoord_apply, show (fun y ↦ F (t₁, t₂, y)) = fun y ↦ G (y 1) from funext hF,
    (hasFDerivAt_comp_coord1 hG).fderiv]; simp [coord1Proj_single]

/-- Non-vacuity witness for `IsCESpacetimeC2`, `SatisfiesEulerOrder1`, `SatisfiesNSFOrder2`, and
`ce_truncated_nsf_system` (Section 2.2, `_main.tex:632-711`; Appendix B, `_main.tex:2092-2384`,
equations `_main.tex:632-647, 2369-2384`) for arbitrary `(Pr, ε)` with non-vanishing viscous stress,
Fourier heat flux, viscous heating, and total NSF energy flux. -/
theorem ce_nsf_nonvacuous_witness (Pr ε : ℝ) :
    let μ₀ : ℝ := tauMom Pr 1 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    let ρ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (2 + z.2.2 1)⁻¹
    let u : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z.2.2 1, 0]
    let T : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (2 + z.2.2 1) * (1 + (μ₀ / 2) * z.2.1)
    let p : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ pressure (ρ z) 1 (T z)
    IsCESpacetimeC2 ρ T u 0 (ε * 0) x₀ ∧
    SatisfiesEulerOrder1 1 2 ρ T u 0 (ε * 0) x₀ ∧
    SatisfiesNSFOrder2 Pr 1 2 1 2 ρ T u 0 (ε * 0) x₀ ∧
    (deriv (fun s ↦ ρ (s, ε * s, x₀)) 0 +
      divVec (fun z α ↦ ρ z * u z α) 0 (ε * 0) x₀ = 0) ∧
    (∀ β : Fin 2, deriv (fun s ↦ ρ (s, ε * s, x₀) * u (s, ε * s, x₀) β) 0 +
      divTensor (fun z α γ ↦ ρ z * u z α * u z γ +
        pressure (ρ z) 1 (T z) * (if α = γ then 1 else 0) +
        ε * nsStressTensor Pr 1 2 1 2 p u z.1 z.2.1 z.2.2 α γ) 0 (ε * 0) x₀ β = 0) ∧
    (deriv (fun s ↦ totalEnergy (ρ (s, ε * s, x₀)) 2 (T (s, ε * s, x₀))
        (u (s, ε * s, x₀))) 0 +
      divVec (fun z α ↦ (totalEnergy (ρ z) 2 (T z) (u z) + pressure (ρ z) 1 (T z)) * u z α +
        ε * fourierHeatFlux Pr 1 2 1 2 p T z.1 z.2.1 z.2.2 α +
        ε * viscousHeatingVec Pr 1 2 1 2 p u z.1 z.2.1 z.2.2 α) 0 (ε * 0) x₀ = 0) ∧
    nsStressTensor Pr 1 2 1 2 p u 0 0 x₀ 0 1 = -μ₀ ∧
    nsStressTensor Pr 1 2 1 2 p u 0 0 x₀ 0 1 ≠ 0 ∧
    fourierHeatFlux Pr 1 2 1 2 p T 0 0 x₀ 1 = -3 * tauTh Pr 1 2 ∧
    fourierHeatFlux Pr 1 2 1 2 p T 0 0 x₀ 1 ≠ 0 ∧
    viscousHeatingVec Pr 1 2 1 2 p u 0 0 x₀ 1 = -(1 / 2 : ℝ) * μ₀ ∧
    viscousHeatingVec Pr 1 2 1 2 p u 0 0 x₀ 1 ≠ 0 ∧
    nsfEnergyFlux Pr 1 2 1 2 p T u 0 0 x₀ 1 = -3 * tauTh Pr 1 2 - μ₀ / 2 ∧
    nsfEnergyFlux Pr 1 2 1 2 p T u 0 0 x₀ 1 ≠ 0 := by
  intro μ₀ x₀ ρ u T p
  have hε0 : ε * (0 : ℝ) = 0 := mul_zero ε
  have hμ0 : 0 < μ₀ := by dsimp [μ₀]; rw [tauMom_def]; split_ifs <;> norm_num
  have hth0 : 0 < tauTh Pr 1 2 := by rw [tauTh_def]; split_ifs <;> norm_num
  have hx0_1 : x₀ 1 = 1 / 2 := rfl
  have hx0_pos : (0 : ℝ) < 2 + x₀ 1 := by rw [hx0_1]; norm_num
  have hρ0_pos : 0 < ρ (0, 0, x₀) := by dsimp [ρ]; positivity
  have hT0_pos : 0 < T (0, 0, x₀) := by dsimp [T]; rw [hx0_1]; norm_num
  have hu_coord : ∀ z (α : Fin 2), u z α = if α = 0 then z.2.2 1 else 0 := fun z α ↦ by
    fin_cases α <;> rfl
  have hp_val : ∀ t₁ y, 2 + y 1 ≠ 0 → p (t₁, 0, y) = 1 := fun t₁ y hy ↦ by
    dsimp [p, ρ, T]; rw [pressure_def]; field_simp [hy]; ring
  have hdx_u : ∀ t₁ t₂ y α β, dxCoord α (fun z ↦ u z β) t₁ t₂ y =
      if α = 1 ∧ β = 0 then 1 else 0 := fun t₁ t₂ y α β ↦ by
    fin_cases β
    · have h := dxCoord_comp_coord1 (F := fun z ↦ u z 0) (t₁ := t₁) (t₂ := t₂) (x := y)
        (fun w ↦ rfl) (hasDerivAt_id (y 1)) α
      fin_cases α <;> simpa using h
    · rw [dxCoord_congr α (G := fun _ ↦ (0 : ℝ)) fun w ↦ rfl, dxCoord_const]
      fin_cases α <;> simp
  have hdiv_u : ∀ t₁ t₂ y, divVec (fun z γ ↦ u z γ) t₁ t₂ y = 0 := fun t₁ t₂ y ↦ by
    rw [divVec_apply, Fin.sum_univ_two, hdx_u, hdx_u]; simp
  have hstress_val : ∀ y, 2 + y 1 ≠ 0 → ∀ α β : Fin 2,
      nsStressTensor Pr 1 2 1 2 p u 0 0 y α β =
        if α = β then 0 else -μ₀ := fun y hy α β ↦ by
    rw [nsStressTensor_apply, shearViscosity_apply, hp_val 0 y hy, hdiv_u, hdx_u, hdx_u]
    dsimp [μ₀]; fin_cases α <;> fin_cases β <;> simp
  have hqF_val : ∀ y, 2 + y 1 ≠ 0 → ∀ β : Fin 2,
      fourierHeatFlux Pr 1 2 1 2 p T 0 0 y β =
        if β = 1 then -3 * tauTh Pr 1 2 else 0 := fun y hy β ↦ by
    rw [fourierHeatFlux_apply, thermalConductivity_apply, hp_val 0 y hy, heatCapacityP_def]
    have hTdx : dxCoord β T 0 0 y = if β = 1 then 1 else 0 := by
      have h := dxCoord_comp_coord1 (F := T) (t₁ := 0) (t₂ := 0) (x := y)
        (G := fun s ↦ (2 + s) * (1 + (μ₀ / 2) * 0))
        (fun w ↦ rfl) (((hasDerivAt_const (y 1) 2).add (hasDerivAt_id (y 1))).mul_const _) β
      simpa using h
    rw [hTdx]; fin_cases β <;> norm_num; ring
  have hqH_val : ∀ y, 2 + y 1 ≠ 0 → ∀ β : Fin 2,
      viscousHeatingVec Pr 1 2 1 2 p u 0 0 y β =
        if β = 1 then -(μ₀ * y 1) else 0 := fun y hy β ↦ by
    rw [viscousHeatingVec_apply, Fin.sum_univ_two, hstress_val y hy 0 β, hstress_val y hy 1 β,
      hu_coord _ 0, hu_coord _ 1]
    fin_cases β <;> simp [mul_comm]
  have hc1_00 : IsCESpacetimeC1 ρ T u 0 0 x₀ := by
    rw [isCESpacetimeC1_iff]
    have h_u0_x : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x₀ :=
      coord1Proj.differentiableAt
    have h_ux : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ u (0, 0, y)) x₀ := by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        coord1Proj.smulRight (EuclideanSpace.single 0 (1 : ℝ))
      have hL : ∀ y, u (0, 0, y) = L y := fun y ↦ by
        ext α; fin_cases α <;> simp [L, coord1Proj, u]
      rw [show (fun y ↦ u (0, 0, y)) = L from funext hL]
      exact L.differentiableAt
    refine ⟨hρ0_pos, hT0_pos, differentiableAt_const (ρ (0, 0, x₀)), ?_,
      differentiableAt_const (T (0, 0, x₀)), ?_, differentiableAt_const (u (0, 0, x₀)), h_ux⟩
    · exact ((differentiableAt_const (2 : ℝ)).add h_u0_x).inv hx0_pos.ne'
    · exact ((differentiableAt_const (2 : ℝ)).add h_u0_x).mul_const (1 + (μ₀ / 2) * (0 : ℝ))
  have hc2_00 : IsCESpacetimeC2 ρ T u 0 0 x₀ := by
    rw [isCESpacetimeC2_iff]
    exact ⟨hc1_00, differentiableAt_const (ρ (0, 0, x₀)),
      ((hasDerivAt_const (0 : ℝ) 1).add ((hasDerivAt_id (0 : ℝ)).const_mul (μ₀ / 2))).const_mul
        (2 + x₀ 1) |>.differentiableAt, differentiableAt_const (u (0, 0, x₀))⟩
  have hdt1_E : dt1 (fun z ↦ totalEnergy (ρ z) 2 (T z) (u z)) 0 0 x₀ = 0 := by
    rw [dt1_congr (G := fun _ ↦ totalEnergy (ρ (0, 0, x₀)) 2 (T (0, 0, x₀)) (u (0, 0, x₀)))
      fun _ ↦ rfl, dt1_const]
  have heul_00 : SatisfiesEulerOrder1 1 2 ρ T u 0 0 x₀ := by
    rw [satisfiesEulerOrder1_iff]
    refine ⟨?_, fun β ↦ ?_, ?_⟩
    · rw [dt1_congr (G := fun _ ↦ ρ (0, 0, x₀)) (fun _ ↦ rfl), dt1_const, divVec_apply,
        Fin.sum_univ_two,
        dxCoord_comp_coord1 (F := fun z ↦ ρ z * u z 0) (t₁ := 0) (t₂ := 0) (x := x₀)
          (G := fun s ↦ (2 + s)⁻¹ * s) (fun w ↦ rfl)
          (((((hasDerivAt_const (x₀ 1) 2).add (hasDerivAt_id (x₀ 1))).inv hx0_pos.ne').mul
            (hasDerivAt_id (x₀ 1))).congr_deriv (rfl)) 0,
        dxCoord_congr 1 (G := fun _ ↦ (0 : ℝ)) fun w ↦ by simp [hu_coord _ 1],
        dxCoord_const]; simp
    · rw [dt1_congr (G := fun _ ↦ ρ (0, 0, x₀) * u (0, 0, x₀) β) (fun _ ↦ rfl), dt1_const,
        divTensor_apply, Fin.sum_univ_two]
      have h0 : dxCoord 0 (fun z ↦ ρ z * u z 0 * u z β + p z * (if (0 : Fin 2) = β then 1 else 0))
          0 0 x₀ = 0 := by
        have hd_x : DifferentiableAt ℝ (fun y ↦ ρ (0, 0, y) * u (0, 0, y) 0 * u (0, 0, y) β +
            p (0, 0, y) * (if (0 : Fin 2) = β then 1 else 0)) x₀ :=
          (((hc1_00.diff_x_rho.mul (hc1_00.diff_x_uCoord 0)).mul
            (hc1_00.diff_x_uCoord β)).add ((hc1_00.diff_x_pressure 1).mul_const _))
        have hd0 : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single 0 (1 : ℝ))
            (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single 0 (1 : ℝ))).const_add x₀
        have hd_x' : HasFDerivAt (fun y ↦ ρ (0, 0, y) * u (0, 0, y) 0 * u (0, 0, y) β +
              p (0, 0, y) * (if (0 : Fin 2) = β then 1 else 0))
            (fderiv ℝ (fun y ↦ ρ (0, 0, y) * u (0, 0, y) 0 * u (0, 0, y) β +
              p (0, 0, y) * (if (0 : Fin 2) = β then 1 else 0)) x₀)
            (x₀ + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by simpa using hd_x.hasFDerivAt
        have hcomp := (hd_x'.comp_hasDerivAt 0 hd0).deriv
        have hconst : (fun s : ℝ ↦ ρ (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) *
              u (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) 0 *
              u (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) β +
              p (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) *
                (if (0 : Fin 2) = β then 1 else 0)) =
            fun _ ↦ ρ (0, 0, x₀) * u (0, 0, x₀) 0 * u (0, 0, x₀) β +
              p (0, 0, x₀) * (if (0 : Fin 2) = β then 1 else 0) := by
          ext s
          have h1 : (x₀ + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x₀ 1 := by simp
          have hρeq : ρ (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) = ρ (0, 0, x₀) :=
            congrArg (fun a ↦ (2 + a)⁻¹) h1
          have hTeq : T (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) = T (0, 0, x₀) :=
            congrArg (fun a ↦ (2 + a) * (1 + (μ₀ / 2) * (0 : ℝ))) h1
          have hu0 : u (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) = u (0, 0, x₀) := by
            ext γ; rw [hu_coord _ γ, hu_coord _ γ, h1]
          have hpeq : p (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) = p (0, 0, x₀) := by
            dsimp [p]; rw [hρeq, hTeq]
          rw [hρeq, hu0, hpeq]
        rw [dxCoord_apply, ← hcomp]; dsimp only [Function.comp_def]; rw [hconst, deriv_const]
      have h1 : dxCoord 1 (fun z ↦ ρ z * u z 1 * u z β + p z * (if (1 : Fin 2) = β then 1 else 0))
          0 0 x₀ = 0 :=
        dxCoord_const_on_open_coord1 x₀ hx0_pos.ne' 0 0 (if (1 : Fin 2) = β then 1 else 0)
          (F := fun z ↦ ρ z * u z 1 * u z β + p z * (if (1 : Fin 2) = β then 1 else 0))
          (fun y hy ↦ by
            dsimp only; rw [hu_coord _ 1, hp_val 0 y hy]
            simp [show (1 : Fin 2) ≠ 0 by decide]) 1
      rw [h0, h1, add_zero, zero_add]
    · rw [hdt1_E, divVec_apply, Fin.sum_univ_two]
      have h0 : dxCoord 0 (fun z ↦
          (totalEnergy (ρ z) 2 (T z) (u z) + p z) * u z 0) 0 0 x₀ = 0 := by
        have hd_x : DifferentiableAt ℝ (fun y ↦
            (totalEnergy (ρ (0, 0, y)) 2 (T (0, 0, y)) (u (0, 0, y)) + p (0, 0, y)) *
              u (0, 0, y) 0) x₀ :=
          ((hc1_00.diff_x_totalEnergy 2).add (hc1_00.diff_x_pressure 1)).mul
            (hc1_00.diff_x_uCoord 0)
        have hd0 : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single 0 (1 : ℝ))
            (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single 0 (1 : ℝ))).const_add x₀
        have hd_x' : HasFDerivAt (fun y ↦
              (totalEnergy (ρ (0, 0, y)) 2 (T (0, 0, y)) (u (0, 0, y)) + p (0, 0, y)) *
                u (0, 0, y) 0)
            (fderiv ℝ (fun y ↦ (totalEnergy (ρ (0, 0, y)) 2 (T (0, 0, y)) (u (0, 0, y)) +
              p (0, 0, y)) * u (0, 0, y) 0) x₀)
            (x₀ + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by simpa using hd_x.hasFDerivAt
        have hcomp := (hd_x'.comp_hasDerivAt 0 hd0).deriv
        have hconst : (fun s : ℝ ↦ (totalEnergy (ρ (0, 0, x₀ + s • EuclideanSpace.single 0 1)) 2
              (T (0, 0, x₀ + s • EuclideanSpace.single 0 1))
              (u (0, 0, x₀ + s • EuclideanSpace.single 0 1)) +
              p (0, 0, x₀ + s • EuclideanSpace.single 0 1)) *
              u (0, 0, x₀ + s • EuclideanSpace.single 0 1) 0) =
            fun _ ↦ (totalEnergy (ρ (0, 0, x₀)) 2 (T (0, 0, x₀)) (u (0, 0, x₀)) +
              p (0, 0, x₀)) * u (0, 0, x₀) 0 := by
          ext s
          have h1 : (x₀ + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x₀ 1 := by simp
          have hρeq : ρ (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) = ρ (0, 0, x₀) :=
            congrArg (fun a ↦ (2 + a)⁻¹) h1
          have hTeq : T (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) = T (0, 0, x₀) :=
            congrArg (fun a ↦ (2 + a) * (1 + (μ₀ / 2) * (0 : ℝ))) h1
          have hu0 : u (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) = u (0, 0, x₀) := by
            ext γ; rw [hu_coord _ γ, hu_coord _ γ, h1]
          have hpeq : p (0, 0, x₀ + s • EuclideanSpace.single 0 (1 : ℝ)) = p (0, 0, x₀) := by
            dsimp [p]; rw [hρeq, hTeq]
          rw [hρeq, hTeq, hu0, hpeq]
        rw [dxCoord_apply, ← hcomp]; dsimp only [Function.comp_def]; rw [hconst, deriv_const]
      have h1 : dxCoord 1 (fun z ↦
          (totalEnergy (ρ z) 2 (T z) (u z) + p z) * u z 1) 0 0 x₀ = 0 := by
        rw [dxCoord_congr 1 (G := fun _ ↦ (0 : ℝ)) fun w ↦ by simp [hu_coord _ 1], dxCoord_const]
      rw [h0, h1, add_zero, zero_add]
  have hdt2_E : dt2 (fun z ↦ totalEnergy (ρ z) 2 (T z) (u z)) 0 0 x₀ = μ₀ := by
    have heval : ∀ s, totalEnergy (ρ (0, s, x₀)) 2 (T (0, s, x₀)) (u (0, s, x₀)) =
        (2 + μ₀ * s) + (1 / 2 : ℝ) * ρ (0, 0, x₀) * ‖u (0, 0, x₀)‖ ^ 2 := fun s ↦ by
      rw [totalEnergy_eq_internal_add_kinetic, internalEnergy_def, kineticEnergy_def]
      have h2 : ρ (0, s, x₀) * 2 * T (0, s, x₀) = 2 + μ₀ * s := by
        dsimp [ρ, T]; field_simp [hx0_pos.ne']
      have hρs : ρ (0, s, x₀) = ρ (0, 0, x₀) := rfl
      have hus : u (0, s, x₀) = u (0, 0, x₀) := rfl
      rw [h2, hρs, hus]
    have hd : HasDerivAt (fun s ↦ (2 + μ₀ * s) + (1 / 2 : ℝ) * ρ (0, 0, x₀) * ‖u (0, 0, x₀)‖ ^ 2)
        μ₀ 0 :=
      (((hasDerivAt_const (0 : ℝ) 2).add ((hasDerivAt_id (0 : ℝ)).const_mul μ₀)).add_const
        ((1 / 2 : ℝ) * ρ (0, 0, x₀) * ‖u (0, 0, x₀)‖ ^ 2)).congr_deriv (by ring)
    rw [dt2_congr (G := fun z ↦ (2 + μ₀ * z.2.1) +
      (1 / 2 : ℝ) * ρ (0, 0, x₀) * ‖u (0, 0, x₀)‖ ^ 2) (fun _ ↦ heval _), dt2_apply, hd.deriv]
  have hnsf_00 : SatisfiesNSFOrder2 Pr 1 2 1 2 ρ T u 0 0 x₀ := by
    rw [satisfiesNSFOrder2_iff]
    refine ⟨(dt2_congr (G := fun _ ↦ ρ (0, 0, x₀)) (fun _ ↦ rfl)).trans (dt2_const _ 0 0 x₀),
      fun β ↦ ?_, ?_⟩
    · rw [dt2_congr (G := fun _ ↦ ρ (0, 0, x₀) * u (0, 0, x₀) β) (fun _ ↦ rfl), dt2_const,
        divTensor_apply, Fin.sum_univ_two,
        dxCoord_const_on_open_coord1 x₀ hx0_pos.ne' 0 0 (if (0 : Fin 2) = β then 0 else -μ₀)
          fun y hy ↦ by dsimp only; rw [hstress_val y hy 0 β],
        dxCoord_const_on_open_coord1 x₀ hx0_pos.ne' 0 0 (if (1 : Fin 2) = β then 0 else -μ₀)
          fun y hy ↦ by dsimp only; rw [hstress_val y hy 1 β],
        add_zero, zero_add]
    · rw [hdt2_E, divVec_apply, Fin.sum_univ_two,
        dxCoord_const_on_open_coord1 x₀ hx0_pos.ne' 0 0 0
          (F := fun z ↦ nsfEnergyFlux Pr 1 2 1 2 p T u z.1 z.2.1 z.2.2 0)
          fun y hy ↦ by
            dsimp only; rw [nsfEnergyFlux_apply, hqF_val y hy 0, hqH_val y hy 0]
            simp [show (0 : Fin 2) ≠ 1 by decide]]
      have hq1_dx : dxCoord 1 (fun z ↦
          nsfEnergyFlux Pr 1 2 1 2 p T u z.1 z.2.1 z.2.2 1) 0 0 x₀ = -μ₀ := by
        have hne : ∀ᶠ y in 𝓝 x₀, 2 + y 1 ≠ 0 :=
          (isOpen_ne.preimage (continuous_const.add coord1Proj.continuous)).mem_nhds hx0_pos.ne'
        have heq : (fun y ↦ nsfEnergyFlux Pr 1 2 1 2 p T u 0 0 y 1) =ᶠ[𝓝 x₀]
            fun y ↦ -3 * tauTh Pr 1 2 - μ₀ * y 1 := hne.mono fun y hy ↦ by
          dsimp only; rw [nsfEnergyFlux_apply, hqF_val y hy 1, hqH_val y hy 1]; simp; ring
        rw [dxCoord_apply, heq.fderiv_eq, (hasFDerivAt_comp_coord1
          (G := fun s ↦ -3 * tauTh Pr 1 2 - μ₀ * s) (g' := -μ₀)
          (((hasDerivAt_const (x₀ 1) (-3 * tauTh Pr 1 2)).sub
            ((hasDerivAt_id (x₀ 1)).const_mul μ₀)).congr_deriv (by ring))).fderiv]
        simp [coord1Proj_single]
      rw [hq1_dx, zero_add]; ring
  have hDρ : HasFDerivAt (fun q : ℝ × ℝ ↦ ρ (q.1, q.2, x₀)) (0 : ℝ × ℝ →L[ℝ] ℝ)
      ((0 : ℝ), (0 : ℝ)) :=
    hasFDerivAt_const (𝕜 := ℝ) (ρ (0, 0, x₀)) ((0 : ℝ), (0 : ℝ))
  have hDu : ∀ β : Fin 2, HasFDerivAt (fun q : ℝ × ℝ ↦ ρ (q.1, q.2, x₀) * u (q.1, q.2, x₀) β)
      (0 : ℝ × ℝ →L[ℝ] ℝ) ((0 : ℝ), (0 : ℝ)) := fun β ↦
    hasFDerivAt_const (𝕜 := ℝ) (ρ (0, 0, x₀) * u (0, 0, x₀) β) ((0 : ℝ), (0 : ℝ))
  have hDE : HasFDerivAt
      (fun q : ℝ × ℝ ↦ totalEnergy (ρ (q.1, q.2, x₀)) 2 (T (q.1, q.2, x₀)) (u (q.1, q.2, x₀)))
      (μ₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) := by
    have heval : (fun q : ℝ × ℝ ↦
          totalEnergy (ρ (q.1, q.2, x₀)) 2 (T (q.1, q.2, x₀)) (u (q.1, q.2, x₀))) =
        fun q : ℝ × ℝ ↦ (2 + μ₀ * q.2) + (1 / 2 : ℝ) * ρ (0, 0, x₀) * ‖u (0, 0, x₀)‖ ^ 2 := by
      ext q; rw [totalEnergy_eq_internal_add_kinetic, internalEnergy_def, kineticEnergy_def]
      have h2 : ρ (q.1, q.2, x₀) * 2 * T (q.1, q.2, x₀) = 2 + μ₀ * q.2 := by
        dsimp [ρ, T]; field_simp [hx0_pos.ne']
      have hρq : ρ (q.1, q.2, x₀) = ρ (0, 0, x₀) := rfl
      have huq : u (q.1, q.2, x₀) = u (0, 0, x₀) := rfl
      rw [h2, hρq, huq]
    rw [heval]
    have hlin := ((hasFDerivAt_const (𝕜 := ℝ) (2 : ℝ) ((0 : ℝ), (0 : ℝ))).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul μ₀)).add
      (hasFDerivAt_const (𝕜 := ℝ) ((1 / 2 : ℝ) * ρ (0, 0, x₀) * ‖u (0, 0, x₀)‖ ^ 2)
        ((0 : ℝ), (0 : ℝ)))
    exact hlin.congr_fderiv (by rw [zero_add, add_zero])
  have hdiff_stress : ∀ α γ : Fin 2, DifferentiableAt ℝ (fun y ↦
      nsStressTensor Pr 1 2 1 2 p u 0 (ε * 0) y α γ) x₀ := fun α γ ↦ by
    rw [hε0]
    exact differentiableAt_const_on_open_coord1 x₀ hx0_pos.ne' (if α = γ then 0 else -μ₀)
      fun y hy ↦ hstress_val y hy α γ
  have hdiff_qF : ∀ α : Fin 2, DifferentiableAt ℝ (fun y ↦
      fourierHeatFlux Pr 1 2 1 2 p T 0 (ε * 0) y α) x₀ := fun α ↦ by
    rw [hε0]
    exact differentiableAt_const_on_open_coord1 x₀ hx0_pos.ne'
      (if α = 1 then -3 * tauTh Pr 1 2 else 0) fun y hy ↦ hqF_val y hy α
  have hdiff_qH : ∀ α : Fin 2, DifferentiableAt ℝ (fun y ↦
      viscousHeatingVec Pr 1 2 1 2 p u 0 (ε * 0) y α) x₀ := fun α ↦ by
    rw [hε0]
    have hne : ∀ᶠ y in 𝓝 x₀, 2 + y 1 ≠ 0 :=
      (isOpen_ne.preimage (continuous_const.add coord1Proj.continuous)).mem_nhds hx0_pos.ne'
    have heq : (fun y ↦ viscousHeatingVec Pr 1 2 1 2 p u 0 0 y α) =ᶠ[𝓝 x₀]
        fun y ↦ if α = 1 then -(μ₀ * y 1) else 0 := hne.mono fun y hy ↦ hqH_val y hy α
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    fin_cases α
    · exact differentiableAt_const 0
    · exact (coord1Proj.differentiableAt.const_mul μ₀).neg
  have hc2_0e : IsCESpacetimeC2 ρ T u 0 (ε * 0) x₀ := by rw [hε0]; exact hc2_00
  have hDρ_0e : HasFDerivAt (fun p : ℝ × ℝ ↦ ρ (p.1, p.2, x₀)) (0 : ℝ × ℝ →L[ℝ] ℝ)
      (0, ε * 0) := by rw [hε0]; exact hDρ
  have hDu_0e : ∀ β : Fin 2,
      HasFDerivAt (fun p : ℝ × ℝ ↦ ρ (p.1, p.2, x₀) * u (p.1, p.2, x₀) β)
        (0 : ℝ × ℝ →L[ℝ] ℝ) (0, ε * 0) := fun β ↦ by rw [hε0]; exact hDu β
  have hDE_0e : HasFDerivAt
      (fun q : ℝ × ℝ ↦ totalEnergy (ρ (q.1, q.2, x₀)) 2 (T (q.1, q.2, x₀)) (u (q.1, q.2, x₀)))
      (μ₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, ε * 0) := by rw [hε0]; exact hDE
  have heul_0e : SatisfiesEulerOrder1 1 2 ρ T u 0 (ε * 0) x₀ := by rw [hε0]; exact heul_00
  have hnsf_0e : SatisfiesNSFOrder2 Pr 1 2 1 2 ρ T u 0 (ε * 0) x₀ := by rw [hε0]; exact hnsf_00
  have htrunc := ce_truncated_nsf_system Pr 1 2 1 2 0 ε ρ T u x₀ hc2_0e
    (0 : ℝ × ℝ →L[ℝ] ℝ) (fun _ ↦ 0) (μ₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) hDρ_0e hDu_0e hDE_0e
    hdiff_stress hdiff_qF hdiff_qH heul_0e hnsf_0e
  have hs01 : nsStressTensor Pr 1 2 1 2 p u 0 0 x₀ 0 1 = -μ₀ := by
    rw [hstress_val x₀ hx0_pos.ne' 0 1]; simp [show (0 : Fin 2) ≠ 1 by decide]
  have hqf1 : fourierHeatFlux Pr 1 2 1 2 p T 0 0 x₀ 1 = -3 * tauTh Pr 1 2 := by
    rw [hqF_val x₀ hx0_pos.ne' 1]; simp
  have hqh1 : viscousHeatingVec Pr 1 2 1 2 p u 0 0 x₀ 1 = -(1 / 2 : ℝ) * μ₀ := by
    rw [hqH_val x₀ hx0_pos.ne' 1]; simp [hx0_1]; ring
  have hflux_eq : nsfEnergyFlux Pr 1 2 1 2 p T u 0 0 x₀ 1 = -3 * tauTh Pr 1 2 - μ₀ / 2 := by
    rw [nsfEnergyFlux_apply, hqf1, hqh1]; ring
  have hne_flux : nsfEnergyFlux Pr 1 2 1 2 p T u 0 0 x₀ 1 ≠ 0 := by
    rw [hflux_eq]; linarith
  exact ⟨hc2_0e, heul_0e, hnsf_0e, htrunc.1, htrunc.2.1, htrunc.2.2,
    hs01, by rw [hs01]; linarith, hqf1, by rw [hqf1]; linarith,
    hqh1, by rw [hqh1]; linarith, hflux_eq, hne_flux⟩

/-! ### 2. Kinetic Chapman--Enskog solvability non-vacuity witness -/

private abbrev basisEq (a b : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fEq 2 1 (WithLp.toLp 2 ![a, b]) 1 1

private lemma basisEq_int (a b : ℝ) : Integrable (basisEq a b) :=
  integrable_fEq 2 1 _ one_pos one_pos

private lemma basisEq_smul_int (a b : ℝ) : Integrable (fun v ↦ basisEq a b v • v) :=
  integrable_smul_fEq 2 1 _ one_pos one_pos

private lemma basisEq_c_int (a b : ℝ) (α : Fin 2) :
    Integrable (fun v ↦ v α * basisEq a b v) :=
  integrable_coord_mul_fEq 2 1 _ one_pos one_pos α

private lemma basisEq_c2_int (a b : ℝ) (α β : Fin 2) :
    Integrable (fun v ↦ v α * v β * basisEq a b v) :=
  integrable_coord2_mul_fEq 2 1 _ one_pos one_pos α β

private lemma basisEq_half_int (a b : ℝ) :
    Integrable (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * basisEq a b v) :=
  integrable_half_norm_sq_mul_fEq 2 1 _ one_pos one_pos

private lemma basisEq_chalf_int (a b : ℝ) (α : Fin 2) :
    Integrable (fun v ↦ v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * basisEq a b v) :=
  integrable_coord_mul_half_norm_sq_mul_fEq 2 1 _ one_pos one_pos α

private lemma basisEq_i (a b : ℝ) : ∫ v, basisEq a b v = 1 :=
  integral_fEq 2 1 _ one_pos one_pos

private lemma basisEq_i_smul (a b : ℝ) :
    ∫ v, basisEq a b v • v = WithLp.toLp 2 ![a, b] := by
  rw [integral_smul_fEq 2 1 (WithLp.toLp 2 ![a, b]) one_pos one_pos, one_smul]

private lemma basisEq_i_c (a b : ℝ) (α : Fin 2) :
    ∫ v, v α * basisEq a b v = if α = 0 then a else b := by
  rw [show ∫ v, v α * basisEq a b v = 1 * (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) α
    from integral_coord_mul_fEq 2 1 (WithLp.toLp 2 ![a, b]) one_pos one_pos α]
  fin_cases α <;> simp

private lemma basisEq_i_c2 (a b : ℝ) (α β : Fin 2) :
    ∫ v, v α * v β * basisEq a b v =
      (if α = 0 then a else b) * (if β = 0 then a else b) +
        (if α = β then 1 else 0) := by
  rw [show ∫ v, v α * v β * basisEq a b v =
    1 * (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) α *
        (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) β +
      1 * 1 * 1 * (if α = β then 1 else 0)
    from integral_coord2_mul_fEq 2 1 (WithLp.toLp 2 ![a, b]) one_pos one_pos α β]
  fin_cases α <;> fin_cases β <;> simp

private lemma basisEq_i_half (a b : ℝ) :
    ∫ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 * basisEq a b v = (a ^ 2 + b ^ 2) / 2 + 1 := by
  rw [show ∫ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 * basisEq a b v =
    1 * (‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / 2) +
      1 * (1 * 1) * ((2 : ℝ) / 2)
    from integral_half_norm_sq_mul_fEq 2 1 (WithLp.toLp 2 ![a, b]) one_pos one_pos,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma basisEq_i_chalf (a b : ℝ) (α : Fin 2) :
    ∫ v, v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * basisEq a b v =
      (if α = 0 then a else b) * ((a ^ 2 + b ^ 2) / 2 + 2) := by
  rw [show ∫ v, v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * basisEq a b v =
    1 * (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) α *
        (‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / 2) +
      1 * (1 * 1) * ((WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) α *
        ((2 : ℝ) + 2) / 2)
    from integral_coord_mul_half_norm_sq_mul_fEq 2 1 (WithLp.toLp 2 ![a, b]) one_pos one_pos α,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases α <;> simp <;> ring

private lemma integrable_lin4 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin d) → E}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) :
    Integrable (fun v ↦ f₁ v + f₂ v - f₃ v - f₄ v) :=
  ((h₁.add h₂).sub h₃).sub h₄

private lemma integral_lin4 {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin d) → E}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) :
    ∫ v, f₁ v + f₂ v - f₃ v - f₄ v =
      (∫ v, f₁ v) + (∫ v, f₂ v) - (∫ v, f₃ v) - (∫ v, f₄ v) := by
  have h12 : Integrable (fun v ↦ f₁ v + f₂ v) := h₁.add h₂
  have h123 : Integrable (fun v ↦ f₁ v + f₂ v - f₃ v) := h12.sub h₃
  rw [integral_sub h123 h₄, integral_sub h12 h₃, integral_add h₁ h₂]

/-- Non-vacuity witness for `HasCESolvabilityK` (`_main.tex:1782-1887`): constructs explicit
smooth kinetic perturbations `(fK, gK)` and quasi-equilibrium perturbations for both energy splits
(`I` and `II`) and both non-unit Prandtl regimes (`Pr = 1/2 < 1` and `Pr = 2 > 1`) with non-zero
shear-stress moment `∫ v₀ v₁ fK dv = 4` and energy-flux moment
`∫ (energyFluxIntegrand split fK gK)_0 dv = 2`. -/
theorem ce_solvability_nonvacuous_witness (split : EnergySplit) :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let fK : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
      fEq 2 1 (WithLp.toLp 2 ![1, 1]) 1 1 v + fEq 2 1 (WithLp.toLp 2 ![-1, -1]) 1 1 v -
        fEq 2 1 (WithLp.toLp 2 ![1, -1]) 1 1 v - fEq 2 1 (WithLp.toLp 2 ![-1, 1]) 1 1 v
    let gK : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
      fEq 2 1 (WithLp.toLp 2 ![1, 0]) 1 1 v - fEq 2 1 (WithLp.toLp 2 ![-1, 0]) 1 1 v
    let gShift : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
      2 * (fEq 2 1 (WithLp.toLp 2 ![0, 1]) 1 1 v - fEq 2 1 (WithLp.toLp 2 ![0, -1]) 1 1 v)
    Integrable fK ∧ Integrable gK ∧ Integrable (fun v ↦ gK v - gShift v) ∧
    Integrable gShift ∧ Integrable (fun v ↦ fK v • v) ∧
    Integrable (energyIntegrand split fK gK) ∧
    Integrable (energyIntegrand split 0 (gK - gShift)) ∧
    Integrable (energyIntegrand split fK gShift) ∧
    (∀ α β : Fin 2, Integrable (fun v ↦ v α * v β * fK v)) ∧
    (∀ α : Fin 2, Integrable (fun v ↦ (energyFluxIntegrand split fK gK v) α)) ∧
    HasCESolvabilityK split (1 / 2) u fK gK 0 (gK - gShift) ∧
    HasCESolvabilityK split 2 u fK gK fK gShift ∧
    ∫ v, v 0 * v 1 * fK v = 4 ∧ ∫ v, v 0 * v 1 * fK v ≠ 0 ∧
    ∫ v, (energyFluxIntegrand split fK gK v) 0 = 2 ∧
    ∫ v, (energyFluxIntegrand split fK gK v) 0 ≠ 0 := by
  intro u fK gK gShift
  have hfK_int : Integrable fK :=
    integrable_lin4 (basisEq_int 1 1) (basisEq_int (-1) (-1))
      (basisEq_int 1 (-1)) (basisEq_int (-1) 1)
  have hgK_int : Integrable gK := (basisEq_int 1 0).sub (basisEq_int (-1) 0)
  have hgSh_int : Integrable gShift :=
    ((basisEq_int 0 1).sub (basisEq_int 0 (-1))).const_mul 2
  have hgDiff_int : Integrable (fun v ↦ gK v - gShift v) := hgK_int.sub hgSh_int
  have hvfK_int : Integrable (fun v ↦ fK v • v) := by
    have h1 := ((basisEq_smul_int 1 1).add (basisEq_smul_int (-1) (-1))).sub
      (basisEq_smul_int 1 (-1)) |>.sub (basisEq_smul_int (-1) 1)
    exact h1.congr (Eventually.of_forall fun v ↦ by
      dsimp only [fK]; simp only [Pi.add_apply, Pi.sub_apply, add_smul, sub_smul])
  have hfK_half_int : Integrable (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * fK v) := by
    have h := integrable_lin4 (basisEq_half_int 1 1) (basisEq_half_int (-1) (-1))
      (basisEq_half_int 1 (-1)) (basisEq_half_int (-1) 1)
    exact h.congr (Eventually.of_forall fun v ↦ by dsimp only [fK]; ring)
  have hfK_2_int : ∀ α β : Fin 2, Integrable (fun v ↦ v α * v β * fK v) := fun α β ↦ by
    have h := integrable_lin4 (basisEq_c2_int 1 1 α β) (basisEq_c2_int (-1) (-1) α β)
      (basisEq_c2_int 1 (-1) α β) (basisEq_c2_int (-1) 1 α β)
    exact h.congr (Eventually.of_forall fun v ↦ by dsimp only [fK]; ring)
  have hfK_chalf_int : ∀ α : Fin 2,
      Integrable (fun v ↦ v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v) := fun α ↦ by
    have h := integrable_lin4 (basisEq_chalf_int 1 1 α) (basisEq_chalf_int (-1) (-1) α)
      (basisEq_chalf_int 1 (-1) α) (basisEq_chalf_int (-1) 1 α)
    exact h.congr (Eventually.of_forall fun v ↦ by dsimp only [fK]; ring)
  have hgK_c_int : ∀ α : Fin 2, Integrable (fun v ↦ v α * gK v) := fun α ↦
    ((basisEq_c_int 1 0 α).sub (basisEq_c_int (-1) 0 α)).congr
      (Eventually.of_forall fun v ↦ by simp only [Pi.sub_apply, gK]; ring)
  have hgSh_c_int : ∀ α : Fin 2, Integrable (fun v ↦ v α * gShift v) := fun α ↦
    (((basisEq_c_int 0 1 α).sub (basisEq_c_int 0 (-1) α)).const_mul 2).congr
      (Eventually.of_forall fun v ↦ by simp only [Pi.sub_apply, gShift]; ring)
  have he_fK_gK_int : Integrable (energyIntegrand split fK gK) := by
    cases split
    · exact hgK_int.congr (Eventually.of_forall fun v ↦
        (energyIntegrand_totalEnergy fK gK v).symm)
    · exact (hgK_int.add hfK_half_int).congr (Eventually.of_forall fun v ↦ by
        simp only [Pi.add_apply, energyIntegrand_internalNonTranslational])
  have he_0_gDiff_int : Integrable (energyIntegrand split 0 (gK - gShift)) := by
    cases split
    · exact hgDiff_int.congr (Eventually.of_forall fun v ↦ by
        simp only [Pi.sub_apply, energyIntegrand_totalEnergy])
    · exact hgDiff_int.congr (Eventually.of_forall fun v ↦ by
        simp only [Pi.sub_apply, Pi.zero_apply, energyIntegrand_internalNonTranslational]; ring)
  have he_fK_gSh_int : Integrable (energyIntegrand split fK gShift) := by
    cases split
    · exact hgSh_int.congr (Eventually.of_forall fun v ↦
        (energyIntegrand_totalEnergy fK gShift v).symm)
    · exact (hgSh_int.add hfK_half_int).congr (Eventually.of_forall fun v ↦ by
        simp only [Pi.add_apply, energyIntegrand_internalNonTranslational])
  have hq_fK_gK_int : ∀ α : Fin 2, Integrable (fun v ↦ (energyFluxIntegrand split fK gK v) α) :=
    fun α ↦ by
      cases split
      · exact (hgK_c_int α).congr (Eventually.of_forall fun v ↦ by
          dsimp only; rw [energyFluxIntegrand_apply, energyIntegrand_totalEnergy]
          simp [PiLp.smul_apply, smul_eq_mul, mul_comm])
      · exact ((hgK_c_int α).add (hfK_chalf_int α)).congr (Eventually.of_forall fun v ↦ by
          simp only [Pi.add_apply, energyFluxIntegrand_apply,
            energyIntegrand_internalNonTranslational, PiLp.smul_apply, smul_eq_mul]; ring)
  have hm0_fK : ∫ v, fK v = 0 := by
    dsimp only [fK]
    rw [integral_lin4 (basisEq_int 1 1) (basisEq_int (-1) (-1))
      (basisEq_int 1 (-1)) (basisEq_int (-1) 1),
      basisEq_i, basisEq_i, basisEq_i, basisEq_i]; norm_num
  have hm0_gK : ∫ v, gK v = 0 := by
    dsimp only [gK]; rw [integral_sub (basisEq_int 1 0) (basisEq_int (-1) 0),
      basisEq_i, basisEq_i, sub_self]
  have hm0_gSh : ∫ v, gShift v = 0 := by
    dsimp only [gShift]; rw [integral_const_mul,
      integral_sub (basisEq_int 0 1) (basisEq_int 0 (-1)), basisEq_i, basisEq_i]; ring
  have hm0_gDiff : ∫ v, (gK - gShift) v = 0 := by
    change ∫ v, gK v - gShift v = 0
    rw [integral_sub hgK_int hgSh_int, hm0_gK, hm0_gSh, sub_zero]
  have hm1_fK : ∫ v, fK v • v = 0 := by
    have h1 : (fun v ↦ fK v • v) = fun v ↦
        basisEq 1 1 v • v + basisEq (-1) (-1) v • v - basisEq 1 (-1) v • v -
          basisEq (-1) 1 v • v := by
      ext v α; dsimp only [fK]; simp [add_smul, sub_smul]
    rw [h1, integral_lin4 (basisEq_smul_int 1 1) (basisEq_smul_int (-1) (-1))
        (basisEq_smul_int 1 (-1)) (basisEq_smul_int (-1) 1),
      basisEq_i_smul, basisEq_i_smul, basisEq_i_smul, basisEq_i_smul]
    ext α; fin_cases α <;> norm_num
  have hhalf_fK : ∫ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 * fK v = 0 := by
    rw [show (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * fK v) = fun v ↦
        (1 / 2 : ℝ) * ‖v‖ ^ 2 * basisEq 1 1 v + (1 / 2 : ℝ) * ‖v‖ ^ 2 * basisEq (-1) (-1) v -
        (1 / 2 : ℝ) * ‖v‖ ^ 2 * basisEq 1 (-1) v - (1 / 2 : ℝ) * ‖v‖ ^ 2 * basisEq (-1) 1 v
      from funext fun v ↦ by dsimp only [fK]; ring,
      integral_lin4 (basisEq_half_int 1 1) (basisEq_half_int (-1) (-1))
        (basisEq_half_int 1 (-1)) (basisEq_half_int (-1) 1),
      basisEq_i_half, basisEq_i_half, basisEq_i_half, basisEq_i_half]
    norm_num
  have hchalf_fK : ∀ α : Fin 2, ∫ v, v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v = 0 := fun α ↦ by
    rw [show (fun v ↦ v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v) = fun v ↦
        v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * basisEq 1 1 v +
        v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * basisEq (-1) (-1) v -
        v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * basisEq 1 (-1) v -
        v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * basisEq (-1) 1 v from funext fun v ↦ by
        dsimp only [fK]; ring,
      integral_lin4 (basisEq_chalf_int 1 1 α) (basisEq_chalf_int (-1) (-1) α)
        (basisEq_chalf_int 1 (-1) α) (basisEq_chalf_int (-1) 1 α),
      basisEq_i_chalf, basisEq_i_chalf, basisEq_i_chalf, basisEq_i_chalf]
    fin_cases α <;> norm_num
  have hc2_fK : ∀ α β : Fin 2,
      ∫ v, v α * v β * fK v = if α = β then 0 else 4 := fun α β ↦ by
    rw [show (fun v ↦ v α * v β * fK v) = fun v ↦
        v α * v β * basisEq 1 1 v + v α * v β * basisEq (-1) (-1) v -
        v α * v β * basisEq 1 (-1) v - v α * v β * basisEq (-1) 1 v from funext fun v ↦ by
        dsimp only [fK]; ring,
      integral_lin4 (basisEq_c2_int 1 1 α β) (basisEq_c2_int (-1) (-1) α β)
        (basisEq_c2_int 1 (-1) α β) (basisEq_c2_int (-1) 1 α β),
      basisEq_i_c2, basisEq_i_c2, basisEq_i_c2, basisEq_i_c2]
    fin_cases α <;> fin_cases β <;> norm_num
  have hc_gK : ∀ α : Fin 2, ∫ v, v α * gK v = if α = 0 then 2 else 0 := fun α ↦ by
    rw [show (fun v ↦ v α * gK v) = fun v ↦
        v α * basisEq 1 0 v - v α * basisEq (-1) 0 v from funext fun v ↦ by
        dsimp only [gK]; ring,
      integral_sub (basisEq_c_int 1 0 α) (basisEq_c_int (-1) 0 α),
      basisEq_i_c, basisEq_i_c]
    fin_cases α <;> norm_num
  have hc_gSh : ∀ α : Fin 2, ∫ v, v α * gShift v = if α = 1 then 4 else 0 := fun α ↦ by
    rw [show (fun v ↦ v α * gShift v) = fun v ↦
        2 * (v α * basisEq 0 1 v - v α * basisEq 0 (-1) v) from funext fun v ↦ by
        dsimp only [gShift]; ring,
      integral_const_mul, integral_sub (basisEq_c_int 0 1 α) (basisEq_c_int 0 (-1) α),
      basisEq_i_c, basisEq_i_c]
    fin_cases α <;> norm_num
  have hflux_fK_gK : ∀ α : Fin 2,
      ∫ v, (energyFluxIntegrand split fK gK v) α = if α = 0 then 2 else 0 := fun α ↦ by
    cases split
    · simpa [energyFluxIntegrand_apply, energyIntegrand_totalEnergy, mul_comm] using hc_gK α
    · rw [show (fun v ↦ (energyFluxIntegrand .internalNonTranslational fK gK v) α) = fun v ↦
          v α * gK v + v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v from funext fun v ↦ by
          simp [energyFluxIntegrand_apply, energyIntegrand_internalNonTranslational]; ring,
        integral_add (hgK_c_int α) (hfK_chalf_int α), hc_gK α, hchalf_fK α, add_zero]
  have hflux_0_gDiff : ∀ α : Fin 2,
      ∫ v, (energyFluxIntegrand split 0 (gK - gShift) v) α =
        if α = 0 then 2 else -4 := fun α ↦ by
    have hsub : ∫ v, v α * (gK v - gShift v) = if α = 0 then 2 else -4 := by
      rw [show (fun v ↦ v α * (gK v - gShift v)) = fun v ↦ v α * gK v - v α * gShift v
          from funext fun v ↦ by ring,
        integral_sub (hgK_c_int α) (hgSh_c_int α), hc_gK α, hc_gSh α]
      fin_cases α <;> norm_num
    cases split
    · simpa [energyFluxIntegrand_apply, energyIntegrand_totalEnergy, mul_comm] using hsub
    · simpa [energyFluxIntegrand_apply, energyIntegrand_internalNonTranslational, mul_comm]
        using hsub
  have hflux_fK_gSh : ∀ α : Fin 2,
      ∫ v, (energyFluxIntegrand split fK gShift v) α = if α = 1 then 4 else 0 := fun α ↦ by
    cases split
    · simpa [energyFluxIntegrand_apply, energyIntegrand_totalEnergy, mul_comm] using hc_gSh α
    · rw [show (fun v ↦ (energyFluxIntegrand .internalNonTranslational fK gShift v) α) = fun v ↦
          v α * gShift v + v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v from funext fun v ↦ by
          simp [energyFluxIntegrand_apply, energyIntegrand_internalNonTranslational]; ring,
        integral_add (hgSh_c_int α) (hfK_chalf_int α), hc_gSh α, hchalf_fK α, add_zero]
  have he_fK_gK : ∫ v, energyIntegrand split fK gK v = 0 := by
    cases split
    · simpa [energyIntegrand_totalEnergy] using hm0_gK
    · rw [show (fun v ↦ energyIntegrand .internalNonTranslational fK gK v) = fun v ↦
          gK v + (1 / 2 : ℝ) * ‖v‖ ^ 2 * fK v from funext fun v ↦ by
          simp [energyIntegrand_internalNonTranslational],
        integral_add hgK_int hfK_half_int, hm0_gK, hhalf_fK, add_zero]
  have he_0_gDiff : ∫ v, energyIntegrand split 0 (gK - gShift) v = 0 := by
    cases split
    · simpa [energyIntegrand_totalEnergy] using hm0_gDiff
    · simpa [energyIntegrand_internalNonTranslational] using hm0_gDiff
  have he_fK_gSh : ∫ v, energyIntegrand split fK gShift v = 0 := by
    cases split
    · simpa [energyIntegrand_totalEnergy] using hm0_gSh
    · rw [show (fun v ↦ energyIntegrand .internalNonTranslational fK gShift v) = fun v ↦
          gShift v + (1 / 2 : ℝ) * ‖v‖ ^ 2 * fK v from funext fun v ↦ by
          simp [energyIntegrand_internalNonTranslational],
        integral_add hgSh_int hfK_half_int, hm0_gSh, hhalf_fK, add_zero]
  have hu_sum_fK : ∀ α : Fin 2,
      ∑ β : Fin 2, u β * ∫ v, v β * v α * fK v = if α = 0 then 0 else 4 := fun α ↦ by
    rw [Fin.sum_univ_two, hc2_fK 0 α, hc2_fK 1 α]
    have hu0 : u 0 = 1 := rfl
    have hu1 : u 1 = 0 := rfl
    rw [hu0, hu1]; fin_cases α <;> norm_num
  have hsol_lt : HasCESolvabilityK split (1 / 2) u fK gK 0 (gK - gShift) := by
    rw [hasCESolvabilityK_of_lt_one _ (by norm_num)]
    refine ⟨⟨by simp, hm0_fK⟩, ⟨by simp, hm1_fK⟩, ⟨he_0_gDiff, he_fK_gK⟩,
      fun α β ↦ by simp, fun α ↦ ?_⟩
    simp only [Pi.zero_apply, mul_zero, integral_zero, Finset.sum_const_zero, sub_zero,
      hflux_0_gDiff α, hflux_fK_gK α, hu_sum_fK α]
    fin_cases α <;> norm_num
  have hsol_gt : HasCESolvabilityK split 2 u fK gK fK gShift := by
    rw [hasCESolvabilityK_of_one_lt _ (by norm_num)]
    refine ⟨⟨hm0_fK, hm0_fK⟩, ⟨hm1_fK, hm1_fK⟩, ⟨he_fK_gSh, he_fK_gK⟩,
      fun α β ↦ rfl, fun α ↦ ?_⟩
    rw [hflux_fK_gSh α, hu_sum_fK α]
    fin_cases α <;> norm_num
  refine ⟨hfK_int, hgK_int, hgDiff_int, hgSh_int, hvfK_int, he_fK_gK_int, he_0_gDiff_int,
    he_fK_gSh_int, hfK_2_int, hq_fK_gK_int, hsol_lt, hsol_gt, ?_, ?_, ?_, ?_⟩
  · simpa using hc2_fK 0 1
  · rw [hc2_fK 0 1]; norm_num
  · simpa using hflux_fK_gK 0
  · rw [hflux_fK_gK 0]; norm_num

end Papers.arxiv_2510_04197
