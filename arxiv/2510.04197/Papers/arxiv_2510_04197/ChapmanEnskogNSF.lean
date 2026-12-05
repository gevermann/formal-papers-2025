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

public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogEuler
public import Papers.arxiv_2510_04197.ChapmanEnskogOrders
public import Papers.arxiv_2510_04197.ChapmanEnskogTransport
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_04197.MaxwellianMoments

/-!
# Chapman--Enskog Order-`ε²` Navier--Stokes--Fourier Recovery

Formalization of Appendix B order-`ε²` multiscale analysis (`_main.tex:2092-2387`) of Strässle,
Hosseini, and Karlin (`arXiv:2510.04197v2`): order-`ε¹` pressure-tensor and energy-flux
constitutive closures, order-`ε²` NSF balance equations, and the truncated NSF system.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Order-`ε¹` constitutive closures -/

/-- Order-`ε¹` pressure-tensor closure: `∫ v_α v_β f⁽¹⁾ dv = (τ_NS)_{αβ}` uniformly for all
`Pr` regimes (`Pr < 1`, `Pr = 1`, `1 < Pr`) (`_main.tex:2105-2174, 2181-2189`). -/
theorem ce_order1_pressure_tensor {d : ℕ} (split : EnergySplit) (Pr τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) {R Cᵥ : ℝ} (hR : 0 < R) (hCᵥ : Cᵥ ≠ 0)
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ fStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ gStar₁ : EuclideanSpace ℝ (Fin d) → ℝ) (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (hf1_eq : ∀ v, ceOrder1Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ fStar₁ t₁ t₂ x v)
    (hsol : HasCESolvabilityK split Pr (u (t₁, t₂, x))
      (f₁ (t₁, t₂, x)) g₁ (fStar₁ (t₁, t₂, x)) gStar₁)
    (hf1_2_int : ∀ α β, Integrable (fun v ↦ v α * v β * f₁ (t₁, t₂, x) v))
    (hfS1_2_int : ∀ α β, Integrable (fun v ↦ v α * v β * fStar₁ (t₁, t₂, x) v))
    (hdt_v2f : ∀ α β, Integrable
      (fun v ↦ v α * v β * dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hdx_v2f : ∀ α β γ, Integrable
      (fun v ↦ v γ * (v α * v β * dxCoord γ (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)))
    (hcomm_dt_v2f : ∀ α β,
      ∫ v, v α * v β * dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
        dt1 (fun z ↦ ∫ v, v α * v β * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)
    (hcomm_dx_v2f : ∀ α β γ,
      ∫ v, v γ * (v α * v β * dxCoord γ (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) =
        dxCoord γ (fun z ↦ ∫ v, v α * v β * v γ * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) :
    ∀ α β : Fin d, ∫ v, v α * v β * f₁ (t₁, t₂, x) v =
      nsStressTensor Pr τ₁ τ₂ R Cᵥ (fun z ↦ pressure (ρ z) R (T z)) u t₁ t₂ x α β := by
  intro α β
  have hT_t1 : ∀ᶠ s in 𝓝 t₁, 0 < T (s, t₂, x) :=
    hc1.diff_t1_T.continuousAt.eventually (Ioi_mem_nhds hc1.pos_T)
  have hT_x : ∀ᶠ y in 𝓝 x, 0 < T (t₁, t₂, y) :=
    hc1.diff_x_T.continuousAt.eventually (Ioi_mem_nhds hc1.pos_T)
  have heq : ∀ v, v α * v β * dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x +
      ∑ γ : Fin d, v γ * (v α * v β * dxCoord γ (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) =
      -(1 / τ₁) * (v α * v β * f₁ (t₁, t₂, x) v) +
      (1 / τ₁ - 1 / τ₂) * (v α * v β * fStar₁ (t₁, t₂, x) v) := fun v ↦ by
    have hv := (ceOrder1Eq_def _ _ _ _ _ _ _ _ _).mp (hf1_eq v)
    rw [dirDeriv_apply] at hv
    have hmul := congr_arg (v α * v β * ·) hv
    dsimp only at hmul; rw [mul_add, Finset.mul_sum] at hmul
    have hsw : ∑ γ : Fin d,
          v γ * (v α * v β * dxCoord γ (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) =
        ∑ γ : Fin d, v α * v β *
          (v γ * dxCoord γ (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) :=
      Finset.sum_congr rfl fun γ _ ↦ by ring
    linarith
  have hint := congr_arg (fun F : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ v, F v) (funext heq)
  rw [integral_add (hdt_v2f α β) (integrable_finsetSum Finset.univ fun γ _ ↦ hdx_v2f α β γ),
    integral_finsetSum Finset.univ fun γ _ ↦ hdx_v2f α β γ,
    integral_add ((hf1_2_int α β).const_mul _) ((hfS1_2_int α β).const_mul _),
    integral_const_mul, integral_const_mul, hcomm_dt_v2f α β] at hint
  simp_rw [hcomm_dx_v2f α β] at hint
  rw [dt1_congr_nhds (G := fun z ↦ ρ z * u z α * u z β +
        pressure (ρ z) R (T z) * (if α = β then 1 else 0))
      (hT_t1.mono fun s hs ↦ by
        dsimp only; rw [integral_coord2_mul_fEq d (ρ (s, t₂, x)) (u (s, t₂, x)) hR hs α β,
          pressure_def]),
    Finset.sum_congr rfl fun γ _ ↦ dxCoord_congr_nhds γ
      (G := fun z ↦ ρ z * u z α * u z β * u z γ + pressure (ρ z) R (T z) * cyc3 (u z) α β γ)
      (hT_x.mono fun y hy ↦ by
        dsimp only; rw [integral_coord3_mul_fEq d (ρ (t₁, t₂, y)) (u (t₁, t₂, y)) hR hy α β γ,
          pressure_def]),
    ce_order1_pressure_tensor_streaming_rhs hCᵥ hc1 heul α β] at hint
  rw [nsStressTensor_apply, shearViscosity_apply]
  rcases lt_trichotomy Pr 1 with hlt | rfl | hgt
  · rw [hasCESolvabilityK_of_lt_one _ hlt] at hsol
    rw [hsol.2.2.2.1 α β, mul_zero, add_zero] at hint
    rw [tauMom_of_le_one hlt.le]
    calc ∫ v, v α * v β * f₁ (t₁, t₂, x) v
        = -τ₁ * (-(1 / τ₁) * ∫ v, v α * v β * f₁ (t₁, t₂, x) v) := by field_simp [hτ₁]
      _ = -τ₁ * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
              R / Cᵥ * divVec (fun z γ ↦ u z γ) t₁ t₂ x * if α = β then 1 else 0)) := by
            rw [← hint]
      _ = _ := by ring
  · rw [hasCESolvabilityK_of_eq_one] at hsol
    have hzero : ∫ v, v α * v β * fStar₁ (t₁, t₂, x) v = 0 := by simp [hsol.2.2.2.1]
    rw [hzero, mul_zero, add_zero] at hint
    rw [tauMom_of_le_one le_rfl]
    calc ∫ v, v α * v β * f₁ (t₁, t₂, x) v
        = -τ₁ * (-(1 / τ₁) * ∫ v, v α * v β * f₁ (t₁, t₂, x) v) := by field_simp [hτ₁]
      _ = -τ₁ * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
              R / Cᵥ * divVec (fun z γ ↦ u z γ) t₁ t₂ x * if α = β then 1 else 0)) := by
            rw [← hint]
      _ = _ := by ring
  · rw [hasCESolvabilityK_of_one_lt _ hgt] at hsol
    rw [hsol.2.2.2.1 α β] at hint
    rw [tauMom_of_one_lt hgt]
    have hrhs : -(1 / τ₁) * (∫ v, v α * v β * f₁ (t₁, t₂, x) v) +
        (1 / τ₁ - 1 / τ₂) * (∫ v, v α * v β * f₁ (t₁, t₂, x) v) =
        -(1 / τ₂) * ∫ v, v α * v β * f₁ (t₁, t₂, x) v := by ring
    rw [hrhs] at hint
    calc ∫ v, v α * v β * f₁ (t₁, t₂, x) v
        = -τ₂ * (-(1 / τ₂) * ∫ v, v α * v β * f₁ (t₁, t₂, x) v) := by field_simp [hτ₂]
      _ = -τ₂ * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
              R / Cᵥ * divVec (fun z γ ↦ u z γ) t₁ t₂ x * if α = β then 1 else 0)) := by
            rw [← hint]
      _ = _ := by ring

/-- Order-`ε¹` total energy flux closure from the pressure-tensor closure
(`_main.tex:2220-2326, 2338-2346`). Valid for both energy splits `I` and `II` and all Prandtl
regimes (with BGK condition `Pr = 1 → τ₁ = τ₂`). -/
theorem ce_order1_energyFlux_of_stress {d : ℕ} (split : EnergySplit) (Pr τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hPr1 : Pr = 1 → τ₁ = τ₂) {R Cᵥ : ℝ} (hR : 0 < R)
    (hCᵥ : Cᵥ ≠ 0) (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ g₁ fStar₁ gStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (hf1_eq : ∀ v, ceOrder1Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ fStar₁ t₁ t₂ x v)
    (hg1_eq : ∀ v, ceOrder1Eq τ₁ τ₂
      (fun z w ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) g₁ gStar₁ t₁ t₂ x v)
    (hsol : HasCESolvabilityK split Pr (u (t₁, t₂, x))
      (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)))
    (hstress : ∀ α β : Fin d, ∫ v, v α * v β * f₁ (t₁, t₂, x) v =
      nsStressTensor Pr τ₁ τ₂ R Cᵥ (fun z ↦ pressure (ρ z) R (T z)) u t₁ t₂ x α β)
    (hq1_int : ∀ β, Integrable (fun v ↦ (energyFluxIntegrand split (f₁ (t₁, t₂, x))
      (g₁ (t₁, t₂, x)) v) β))
    (hqS1_int : ∀ β, Integrable (fun v ↦ (energyFluxIntegrand split (fStar₁ (t₁, t₂, x))
      (gStar₁ (t₁, t₂, x)) v) β))
    (hdt_q : ∀ β, Integrable (fun v ↦ v β * energyIntegrand split
      (fun w ↦ dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
      (fun w ↦ dt1 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v))
    (hdx_q : ∀ α β, Integrable (fun v ↦ v α * v β * energyIntegrand split
      (fun w ↦ dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
      (fun w ↦ dxCoord α (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v))
    (hcomm_dt_q : ∀ β, ∫ v, v β * energyIntegrand split
        (fun w ↦ dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dt1 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      dt1 (fun z ↦ ∫ v, v β * energyIntegrand split
        (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x)
    (hcomm_dx_q : ∀ α β, ∫ v, v α * v β * energyIntegrand split
        (fun w ↦ dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dxCoord α (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      dxCoord α (fun z ↦ ∫ v, v α * v β * energyIntegrand split
        (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x) :
    ∀ β : Fin d, ∫ v, (energyFluxIntegrand split (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) v) β =
      nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun z ↦ pressure (ρ z) R (T z)) T u t₁ t₂ x β := by
  intro β
  have hT_t1 : ∀ᶠ s in 𝓝 t₁, 0 < T (s, t₂, x) :=
    hc1.diff_t1_T.continuousAt.eventually (Ioi_mem_nhds hc1.pos_T)
  have hT_x : ∀ᶠ y in 𝓝 x, 0 < T (t₁, t₂, y) :=
    hc1.diff_x_T.continuousAt.eventually (Ioi_mem_nhds hc1.pos_T)
  have heq : ∀ v, v β * energyIntegrand split
        (fun w ↦ dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dt1 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v +
      ∑ α : Fin d, v α * v β * energyIntegrand split
        (fun w ↦ dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dxCoord α (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      -(1 / τ₁) * (energyFluxIntegrand split (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) v) β +
      (1 / τ₁ - 1 / τ₂) *
        (energyFluxIntegrand split (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)) v) β := fun v ↦ by
    have hf := (ceOrder1Eq_def _ _ _ _ _ _ _ _ _).mp (hf1_eq v)
    have hg := (ceOrder1Eq_def _ _ _ _ _ _ _ _ _).mp (hg1_eq v)
    rw [dirDeriv_apply] at hf hg
    simp only [energyFluxIntegrand_apply, PiLp.smul_apply, smul_eq_mul]
    cases split <;>
      simp only [energyIntegrand_totalEnergy, energyIntegrand_internalNonTranslational]
    · have hmul := congr_arg (v β * ·) hg
      dsimp only at hmul; rw [mul_add, Finset.mul_sum] at hmul
      have hsw : ∑ α : Fin d, v α * v β *
            dxCoord α (fun z ↦ gEq .totalEnergy d (ρ z) (u z) R Cᵥ (T z) v) t₁ t₂ x =
          ∑ α : Fin d, v β * (v α *
            dxCoord α (fun z ↦ gEq .totalEnergy d (ρ z) (u z) R Cᵥ (T z) v) t₁ t₂ x) :=
        Finset.sum_congr rfl fun α _ ↦ by ring
      linarith
    · have hmul := congr_arg (v β * ·) hg
      have hmul2 := congr_arg (v β * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * ·) hf
      dsimp only at hmul hmul2; rw [mul_add, Finset.mul_sum] at hmul hmul2
      have hsw : ∑ α : Fin d, v α * v β *
            (dxCoord α (fun z ↦ gEq .internalNonTranslational d (ρ z) (u z) R Cᵥ (T z) v)
              t₁ t₂ x + (1 / 2 : ℝ) * ‖v‖ ^ 2 *
                dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) =
          (∑ α : Fin d, v β * (v α * dxCoord α
            (fun z ↦ gEq .internalNonTranslational d (ρ z) (u z) R Cᵥ (T z) v) t₁ t₂ x)) +
          ∑ α : Fin d, v β * ((1 / 2 : ℝ) * ‖v‖ ^ 2) *
            (v α * dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ by ring
      linarith
  have hint := congr_arg (fun F : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ v, F v) (funext heq)
  rw [integral_add (hdt_q β) (integrable_finsetSum Finset.univ fun α _ ↦ hdx_q α β),
    integral_finsetSum Finset.univ fun α _ ↦ hdx_q α β,
    integral_add ((hq1_int β).const_mul _) ((hqS1_int β).const_mul _),
    integral_const_mul, integral_const_mul, hcomm_dt_q β] at hint
  simp_rw [hcomm_dx_q _ β] at hint
  rw [dt1_congr_nhds (G := fun z ↦
        u z β * (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)))
      (hT_t1.mono fun s hs ↦ by
        dsimp only; rw [integral_coord_mul_energyIntegrand_eq split d (ρ (s, t₂, x))
          (u (s, t₂, x)) hR Cᵥ hs β, pressure_def]),
    Finset.sum_congr rfl fun α _ ↦ dxCoord_congr_nhds α
      (G := fun z ↦ ρ z * R * T z * u z α * u z β +
        (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
          (u z α * u z β + R * T z * (if α = β then 1 else 0)))
      (hT_x.mono fun y hy ↦ by
        dsimp only; rw [integral_coord2_mul_energyIntegrand_eq split d (ρ (t₁, t₂, y))
          (u (t₁, t₂, y)) hR Cᵥ hy α β, pressure_def]),
    ce_order1_energyFlux_streaming_rhs hCᵥ hc1 heul β] at hint
  let F₁ : ℝ := ∫ v, (energyFluxIntegrand split (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) v) β
  let Fₛ : ℝ := ∫ v, (energyFluxIntegrand split (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)) v) β
  let Q₁ : ℝ := F₁ - ∑ α : Fin d, u (t₁, t₂, x) α * ∫ v, v α * v β * f₁ (t₁, t₂, x) v
  let H : ℝ := ∑ α : Fin d, u (t₁, t₂, x) α * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
    (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
      (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)))
  have hVH : viscousHeatingVec Pr τ₁ τ₂ R Cᵥ (fun z ↦ pressure (ρ z) R (T z)) u t₁ t₂ x β =
      -(tauMom Pr τ₁ τ₂ * H) := by
    rw [viscousHeatingVec_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [nsStressTensor_apply, shearViscosity_apply]; ring
  have hF1_eq : F₁ = Q₁ - tauMom Pr τ₁ τ₂ * H := by
    dsimp only [Q₁]
    have hsum : ∑ α : Fin d, u (t₁, t₂, x) α * ∫ v, v α * v β * f₁ (t₁, t₂, x) v =
        -(tauMom Pr τ₁ τ₂ * H) := by
      simp_rw [hstress]
      rw [← viscousHeatingVec_apply, hVH]
    linarith
  have hQ1 : Q₁ = fourierHeatFlux Pr τ₁ τ₂ R Cᵥ (fun z ↦ pressure (ρ z) R (T z)) T t₁ t₂ x β := by
    rw [fourierHeatFlux_apply, thermalConductivity_apply]
    change _ = -(1 / τ₁) * F₁ + (1 / τ₁ - 1 / τ₂) * Fₛ at hint
    rcases lt_trichotomy Pr 1 with hlt | rfl | hgt
    · rw [hasCESolvabilityK_of_lt_one _ hlt] at hsol
      have h0 : ∑ α : Fin d, u (t₁, t₂, x) α * ∫ v, v α * v β * fStar₁ (t₁, t₂, x) v = 0 :=
        Finset.sum_eq_zero fun α _ ↦ by rw [hsol.2.2.2.1 α β, mul_zero]
      have hFs_eq : Fₛ = Q₁ := by have h := hsol.2.2.2.2 β; rw [h0, sub_zero] at h; exact h
      have hmom := tauMom_of_le_one hlt.le
      have hth := tauTh_of_le_one hlt.le
      rw [hF1_eq, hFs_eq, hmom] at hint
      have hsimp : -(1 / τ₁) * (Q₁ - τ₁ * H) + (1 / τ₁ - 1 / τ₂) * Q₁ = -(1 / τ₂) * Q₁ + H := by
        field_simp [hτ₁, hτ₂]; ring
      rw [hsimp] at hint; rw [hth]
      have hq : -(1 / τ₂) * Q₁ =
          pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x := by
        linarith
      calc Q₁ = -τ₂ * (-(1 / τ₂) * Q₁) := by field_simp [hτ₂]
        _ = -τ₂ * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x) := by rw [hq]
        _ = -(τ₂ * pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * heatCapacityP R Cᵥ) *
            dxCoord β T t₁ t₂ x := by ring
    · rw [hasCESolvabilityK_of_eq_one] at hsol
      rcases hsol.2.2.2 with ⟨hfz, hgz⟩
      have hFs0 : Fₛ = 0 := by
        dsimp only [Fₛ]
        cases split <;> simp [energyFluxIntegrand_apply, hfz, hgz]
      have hτeq : τ₁ = τ₂ := hPr1 rfl
      rw [hFs0, mul_zero, add_zero, hF1_eq, tauMom_of_le_one le_rfl] at hint
      have hsimp : -(1 / τ₁) * (Q₁ - τ₁ * H) = -(1 / τ₁) * Q₁ + H := by
        field_simp [hτ₁]; ring
      rw [hsimp] at hint; rw [tauTh_of_le_one le_rfl, ← hτeq]
      have hq : -(1 / τ₁) * Q₁ =
          pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x := by
        linarith
      calc Q₁ = -τ₁ * (-(1 / τ₁) * Q₁) := by field_simp [hτ₁]
        _ = -τ₁ * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x) := by rw [hq]
        _ = -(τ₁ * pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * heatCapacityP R Cᵥ) *
            dxCoord β T t₁ t₂ x := by ring
    · rw [hasCESolvabilityK_of_one_lt _ hgt] at hsol
      have hFs_eq : Fₛ = -(tauMom Pr τ₁ τ₂ * H) := by
        have h := hsol.2.2.2.2 β
        have hs : ∑ α : Fin d, u (t₁, t₂, x) α * ∫ v, v α * v β * fStar₁ (t₁, t₂, x) v =
            -(tauMom Pr τ₁ τ₂ * H) := by
          simp_rw [hsol.2.2.2.1, hstress]
          rw [← viscousHeatingVec_apply, hVH]
        linarith
      have hmom := tauMom_of_one_lt hgt
      have hth := tauTh_of_one_lt hgt
      rw [hF1_eq, hFs_eq, hmom] at hint
      have hsimp : -(1 / τ₁) * (Q₁ - τ₂ * H) + (1 / τ₁ - 1 / τ₂) * -(τ₂ * H) =
          -(1 / τ₁) * Q₁ + H := by field_simp [hτ₁, hτ₂]; ring
      rw [hsimp] at hint; rw [hth]
      have hq : -(1 / τ₁) * Q₁ =
          pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x := by
        linarith
      calc Q₁ = -τ₁ * (-(1 / τ₁) * Q₁) := by field_simp [hτ₁]
        _ = -τ₁ * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
            heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x) := by rw [hq]
        _ = -(τ₁ * pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * heatCapacityP R Cᵥ) *
            dxCoord β T t₁ t₂ x := by ring
  change F₁ = _
  rw [nsfEnergyFlux_apply, hF1_eq, hQ1, hVH]; ring

/-- Full order-`ε¹` total energy flux closure without pre-supplying `hstress`
(`_main.tex:2220-2326, 2338-2346`). -/
theorem ce_order1_energyFlux {d : ℕ} (split : EnergySplit) (Pr τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hPr1 : Pr = 1 → τ₁ = τ₂) {R Cᵥ : ℝ} (hR : 0 < R)
    (hCᵥ : Cᵥ ≠ 0) (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ g₁ fStar₁ gStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (hf1_eq : ∀ v, ceOrder1Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ fStar₁ t₁ t₂ x v)
    (hg1_eq : ∀ v, ceOrder1Eq τ₁ τ₂
      (fun z w ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) g₁ gStar₁ t₁ t₂ x v)
    (hsol : HasCESolvabilityK split Pr (u (t₁, t₂, x))
      (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)))
    (hf1_2_int : ∀ α β, Integrable (fun v ↦ v α * v β * f₁ (t₁, t₂, x) v))
    (hfS1_2_int : ∀ α β, Integrable (fun v ↦ v α * v β * fStar₁ (t₁, t₂, x) v))
    (hdt_v2f : ∀ α β, Integrable
      (fun v ↦ v α * v β * dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hdx_v2f : ∀ α β γ, Integrable
      (fun v ↦ v γ * (v α * v β * dxCoord γ (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)))
    (hcomm_dt_v2f : ∀ α β,
      ∫ v, v α * v β * dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
        dt1 (fun z ↦ ∫ v, v α * v β * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)
    (hcomm_dx_v2f : ∀ α β γ,
      ∫ v, v γ * (v α * v β * dxCoord γ (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) =
        dxCoord γ (fun z ↦ ∫ v, v α * v β * v γ * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)
    (hq1_int : ∀ β, Integrable (fun v ↦ (energyFluxIntegrand split (f₁ (t₁, t₂, x))
      (g₁ (t₁, t₂, x)) v) β))
    (hqS1_int : ∀ β, Integrable (fun v ↦ (energyFluxIntegrand split (fStar₁ (t₁, t₂, x))
      (gStar₁ (t₁, t₂, x)) v) β))
    (hdt_q : ∀ β, Integrable (fun v ↦ v β * energyIntegrand split
      (fun w ↦ dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
      (fun w ↦ dt1 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v))
    (hdx_q : ∀ α β, Integrable (fun v ↦ v α * v β * energyIntegrand split
      (fun w ↦ dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
      (fun w ↦ dxCoord α (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v))
    (hcomm_dt_q : ∀ β, ∫ v, v β * energyIntegrand split
        (fun w ↦ dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dt1 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      dt1 (fun z ↦ ∫ v, v β * energyIntegrand split
        (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x)
    (hcomm_dx_q : ∀ α β, ∫ v, v α * v β * energyIntegrand split
        (fun w ↦ dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dxCoord α (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      dxCoord α (fun z ↦ ∫ v, v α * v β * energyIntegrand split
        (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x) :
    ∀ β : Fin d, ∫ v, (energyFluxIntegrand split (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) v) β =
      nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun z ↦ pressure (ρ z) R (T z)) T u t₁ t₂ x β :=
  ce_order1_energyFlux_of_stress split Pr τ₁ τ₂ hτ₁ hτ₂ hPr1 hR hCᵥ ρ T u f₁ g₁ fStar₁ gStar₁
    t₁ t₂ x hc1 heul hf1_eq hg1_eq hsol
    (ce_order1_pressure_tensor split Pr τ₁ τ₂ hτ₁ hτ₂ hR hCᵥ ρ T u f₁ fStar₁
      (g₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)) t₁ t₂ x hc1 heul hf1_eq hsol hf1_2_int hfS1_2_int
      hdt_v2f hdx_v2f hcomm_dt_v2f hcomm_dx_v2f)
    hq1_int hqS1_int hdt_q hdx_q hcomm_dt_q hcomm_dx_q

/-! ### 3. Order-`ε²` NSF balance equations and truncated NSF system -/

/-- Spacetime regularity for `ε²`-level NSF recovery: `IsCESpacetimeC1` plus `t₂`-derivatives. -/
def IsCESpacetimeC2 {d : ℕ} (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsCESpacetimeC1 ρ T u t₁ t₂ x ∧
  DifferentiableAt ℝ (fun s ↦ ρ (t₁, s, x)) t₂ ∧
  DifferentiableAt ℝ (fun s ↦ T (t₁, s, x)) t₂ ∧
  DifferentiableAt ℝ (fun s ↦ u (t₁, s, x)) t₂

theorem isCESpacetimeC2_iff {d : ℕ} (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCESpacetimeC2 ρ T u t₁ t₂ x ↔
      IsCESpacetimeC1 ρ T u t₁ t₂ x ∧
      DifferentiableAt ℝ (fun s ↦ ρ (t₁, s, x)) t₂ ∧
      DifferentiableAt ℝ (fun s ↦ T (t₁, s, x)) t₂ ∧
      DifferentiableAt ℝ (fun s ↦ u (t₁, s, x)) t₂ := by rw [IsCESpacetimeC2.eq_1]

section SpacetimeC2API
variable {d : ℕ} {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
theorem IsCESpacetimeC2.c1 (h : IsCESpacetimeC2 ρ T u t₁ t₂ x) :
    IsCESpacetimeC1 ρ T u t₁ t₂ x := ((isCESpacetimeC2_iff _ _ _ _ _ _).mp h).1
theorem IsCESpacetimeC2.diff_t2_rho (h : IsCESpacetimeC2 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun s ↦ ρ (t₁, s, x)) t₂ := ((isCESpacetimeC2_iff _ _ _ _ _ _).mp h).2.1
theorem IsCESpacetimeC2.diff_t2_T (h : IsCESpacetimeC2 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun s ↦ T (t₁, s, x)) t₂ := ((isCESpacetimeC2_iff _ _ _ _ _ _).mp h).2.2.1
theorem IsCESpacetimeC2.diff_t2_u (h : IsCESpacetimeC2 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun s ↦ u (t₁, s, x)) t₂ := ((isCESpacetimeC2_iff _ _ _ _ _ _).mp h).2.2.2
theorem IsCESpacetimeC2.diff_t2_uCoord (h : IsCESpacetimeC2 ρ T u t₁ t₂ x) (α : Fin d) :
    DifferentiableAt ℝ (fun s ↦ u (t₁, s, x) α) t₂ :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) α).differentiableAt).comp t₂ h.diff_t2_u
end SpacetimeC2API

/-- Order-`ε²` Navier--Stokes--Fourier balance equations (`_main.tex:2094, 2177, 2333`). -/
def SatisfiesNSFOrder2 {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  dt2 ρ t₁ t₂ x = 0 ∧
  (∀ β : Fin d, dt2 (fun z ↦ ρ z * u z β) t₁ t₂ x +
    divTensor (fun z α γ ↦
      nsStressTensor Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α γ)
      t₁ t₂ x β = 0) ∧
  dt2 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x +
    divVec (fun z α ↦
      nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) T u z.1 z.2.1 z.2.2 α)
      t₁ t₂ x = 0

theorem satisfiesNSFOrder2_iff {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesNSFOrder2 Pr τ₁ τ₂ R Cᵥ ρ T u t₁ t₂ x ↔
      dt2 ρ t₁ t₂ x = 0 ∧
      (∀ β : Fin d, dt2 (fun z ↦ ρ z * u z β) t₁ t₂ x +
        divTensor (fun z α γ ↦
          nsStressTensor Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α γ)
          t₁ t₂ x β = 0) ∧
      dt2 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x +
        divVec (fun z α ↦
          nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) T u z.1 z.2.1 z.2.2 α)
          t₁ t₂ x = 0 := by rw [SatisfiesNSFOrder2.eq_1]

/-- Order-`ε²` continuity equation `∂_{t₂} ρ = 0` (`_main.tex:2093-2097`). -/
theorem ce_order2_continuity {d : ℕ} (τ₁ τ₂ : ℝ) {R : ℝ} (hR : 0 < R)
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (f₁ f₂ fStar₂ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hT_pos : 0 < T (t₁, t₂, x)) (hT_t2 : DifferentiableAt ℝ (fun s ↦ T (t₁, s, x)) t₂)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf2_eq : ∀ v,
      ceOrder2Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ f₂ fStar₂ t₁ t₂ x v)
    (hf2_int : Integrable (f₂ (t₁, t₂, x))) (hfS2_int : Integrable (fStar₂ (t₁, t₂, x)))
    (hf2_0 : ∫ v, f₂ (t₁, t₂, x) v = 0) (hfS2_0 : ∫ v, fStar₂ (t₁, t₂, x) v = 0)
    (hmass1_t1 : ∀ᶠ s in 𝓝 t₁, ∫ v, f₁ (s, t₂, x) v = 0)
    (hmom1_x : ∀ α : Fin d, ∀ᶠ y in 𝓝 x, ∫ v, v α * f₁ (t₁, t₂, y) v = 0)
    (hdt1_f1 : Integrable (fun v ↦ dt1 (fun z ↦ f₁ z v) t₁ t₂ x))
    (hdx_f1 : ∀ α : Fin d, Integrable (fun v ↦ v α * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x))
    (hdt2_f0 : Integrable (fun v ↦ dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hcomm_dt1_f1 :
      ∫ v, dt1 (fun z ↦ f₁ z v) t₁ t₂ x = dt1 (fun z ↦ ∫ v, f₁ z v) t₁ t₂ x)
    (hcomm_dx_f1 : ∀ α : Fin d,
      ∫ v, v α * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x =
        dxCoord α (fun z ↦ ∫ v, v α * f₁ z v) t₁ t₂ x)
    (hcomm_dt2_f0 :
      ∫ v, dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
        dt2 (fun z ↦ ∫ v, fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) :
    dt2 ρ t₁ t₂ x = 0 := by
  have hT_nhds : ∀ᶠ s in 𝓝 t₂, 0 < T (t₁, s, x) :=
    hT_t2.continuousAt.eventually (Ioi_mem_nhds hT_pos)
  have heq : ∀ v,
      (dt1 (fun z ↦ f₁ z v) t₁ t₂ x + dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) +
      ∑ α : Fin d, v α * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x =
      -(1 / τ₁) * f₂ (t₁, t₂, x) v + (1 / τ₁ - 1 / τ₂) * fStar₂ (t₁, t₂, x) v := fun v ↦ by
    have hv := (ceOrder2Eq_def _ _ _ _ _ _ _ _ _ _).mp (hf2_eq v)
    rw [dirDeriv_apply] at hv; linarith
  have hsum := integral_balance_eq_zero τ₁ τ₂ (hdt1_f1.add hdt2_f0) hdx_f1 hf2_int hfS2_int
    hf2_0 hfS2_0 heq
  dsimp only [Pi.add_apply] at hsum
  rw [integral_add hdt1_f1 hdt2_f0, hcomm_dt1_f1, hcomm_dt2_f0] at hsum
  simp_rw [hcomm_dx_f1] at hsum
  have h1 : dt1 (fun z ↦ ∫ v, f₁ z v) t₁ t₂ x = 0 := by
    rw [dt1_congr_nhds (F := fun z ↦ ∫ v, f₁ z v) (G := fun _ ↦ (0 : ℝ)) hmass1_t1, dt1_const]
  have h2 : ∀ α : Fin d, dxCoord α (fun z ↦ ∫ v, v α * f₁ z v) t₁ t₂ x = 0 := fun α ↦ by
    rw [dxCoord_congr_nhds α (F := fun z ↦ ∫ v, v α * f₁ z v) (G := fun _ ↦ (0 : ℝ))
      (hmom1_x α), dxCoord_const]
  have h3 : dt2 (fun z ↦ ∫ v, fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x = dt2 ρ t₁ t₂ x :=
    dt2_congr_nhds (G := ρ) (hT_nhds.mono fun s hs ↦ by
      dsimp only; exact integral_fEq d (ρ (t₁, s, x)) (u (t₁, s, x)) hR hs)
  rw [h1, h3] at hsum
  simp_rw [h2, Finset.sum_const_zero] at hsum; linarith

/-- Raw order-`ε²` momentum equation `∂_{t₂}(ρ u) + ∇·∫ v ⊗ v f⁽¹⁾ dv = 0`
(`_main.tex:2100`). -/
theorem ce_order2_momentum_raw {d : ℕ} (τ₁ τ₂ : ℝ) {R : ℝ} (hR : 0 < R)
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ f₂ fStar₂ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hT_pos : 0 < T (t₁, t₂, x)) (hT_t2 : DifferentiableAt ℝ (fun s ↦ T (t₁, s, x)) t₂)
    (hf2_eq : ∀ v,
      ceOrder2Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ f₂ fStar₂ t₁ t₂ x v)
    (hvf2_int : Integrable (fun v ↦ f₂ (t₁, t₂, x) v • v))
    (hvfS2_int : Integrable (fun v ↦ fStar₂ (t₁, t₂, x) v • v))
    (hvf2_0 : ∫ v, f₂ (t₁, t₂, x) v • v = 0) (hvfS2_0 : ∫ v, fStar₂ (t₁, t₂, x) v • v = 0)
    (hmom1_t1 : ∀ β : Fin d, ∀ᶠ s in 𝓝 t₁, ∫ v, v β * f₁ (s, t₂, x) v = 0)
    (hdt1_vf1 : ∀ β : Fin d, Integrable (fun v ↦ v β * dt1 (fun z ↦ f₁ z v) t₁ t₂ x))
    (hdx_v2f1 : ∀ α β : Fin d,
      Integrable (fun v ↦ v α * v β * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x))
    (hdt2_vf0 : ∀ β : Fin d,
      Integrable (fun v ↦ v β * dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hcomm_dt1_vf1 : ∀ β : Fin d,
      ∫ v, v β * dt1 (fun z ↦ f₁ z v) t₁ t₂ x = dt1 (fun z ↦ ∫ v, v β * f₁ z v) t₁ t₂ x)
    (hcomm_dx_v2f1 : ∀ α β : Fin d,
      ∫ v, v α * v β * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x =
        dxCoord α (fun z ↦ ∫ v, v α * v β * f₁ z v) t₁ t₂ x)
    (hcomm_dt2_vf0 : ∀ β : Fin d,
      ∫ v, v β * dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
        dt2 (fun z ↦ ∫ v, v β * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) (β : Fin d) :
    dt2 (fun z ↦ ρ z * u z β) t₁ t₂ x +
      divTensor (fun z α γ ↦ ∫ v, v α * v γ * f₁ z v) t₁ t₂ x β = 0 := by
  have hT_nhds : ∀ᶠ s in 𝓝 t₂, 0 < T (t₁, s, x) :=
    hT_t2.continuousAt.eventually (Ioi_mem_nhds hT_pos)
  have hvf2_c : Integrable (fun v ↦ v β * f₂ (t₁, t₂, x) v) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) β).integrable_comp hvf2_int).congr
      (Eventually.of_forall fun v ↦ by simp [mul_comm])
  have hvfS2_c : Integrable (fun v ↦ v β * fStar₂ (t₁, t₂, x) v) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) β).integrable_comp hvfS2_int).congr
      (Eventually.of_forall fun v ↦ by simp [mul_comm])
  have heq : ∀ v, (v β * dt1 (fun z ↦ f₁ z v) t₁ t₂ x +
        v β * dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) +
      ∑ α : Fin d, v α * v β * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x =
      -(1 / τ₁) * (v β * f₂ (t₁, t₂, x) v) + (1 / τ₁ - 1 / τ₂) * (v β * fStar₂ (t₁, t₂, x) v) :=
    fun v ↦ by
      have hv := (ceOrder2Eq_def _ _ _ _ _ _ _ _ _ _).mp (hf2_eq v)
      rw [dirDeriv_apply] at hv
      have hmul := congr_arg (v β * ·) hv; dsimp only at hmul; rw [mul_add, mul_add, Finset.mul_sum]
        at hmul
      have hsw : ∑ α : Fin d, v α * v β * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x =
          ∑ α : Fin d, v β * (v α * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x) :=
        Finset.sum_congr rfl fun α _ ↦ by ring
      linarith
  have hsum := integral_balance_eq_zero τ₁ τ₂ ((hdt1_vf1 β).add (hdt2_vf0 β))
    (fun α ↦ hdx_v2f1 α β) hvf2_c hvfS2_c (integral_coord_mul_eq_zero_of_smul hvf2_int hvf2_0 β)
    (integral_coord_mul_eq_zero_of_smul hvfS2_int hvfS2_0 β) heq
  dsimp only [Pi.add_apply] at hsum
  rw [integral_add (hdt1_vf1 β) (hdt2_vf0 β), hcomm_dt1_vf1 β, hcomm_dt2_vf0 β] at hsum
  simp_rw [hcomm_dx_v2f1 _ β] at hsum
  have h1 : dt1 (fun z ↦ ∫ v, v β * f₁ z v) t₁ t₂ x = 0 := by
    rw [dt1_congr_nhds (F := fun z ↦ ∫ v, v β * f₁ z v) (G := fun _ ↦ (0 : ℝ)) (hmom1_t1 β),
      dt1_const]
  have h2 : dt2 (fun z ↦ ∫ v, v β * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
      dt2 (fun z ↦ ρ z * u z β) t₁ t₂ x :=
    dt2_congr_nhds (G := fun z ↦ ρ z * u z β) (hT_nhds.mono fun s hs ↦ by
      dsimp only; exact integral_coord_mul_fEq d (ρ (t₁, s, x)) (u (t₁, s, x)) hR hs β)
  rw [h1, h2, zero_add] at hsum; rwa [divTensor_apply]

/-- Order-`ε²` NSF momentum equation `∂_{t₂}(ρ u) + ∇·τ_NS = 0` (`_main.tex:2176-2179`). -/
theorem ce_order2_momentum {d : ℕ} (Pr τ₁ τ₂ : ℝ) {R Cᵥ : ℝ} (hR : 0 < R)
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ f₂ fStar₂ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hT_pos : 0 < T (t₁, t₂, x)) (hT_t2 : DifferentiableAt ℝ (fun s ↦ T (t₁, s, x)) t₂)
    (hf2_eq : ∀ v,
      ceOrder2Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ f₂ fStar₂ t₁ t₂ x v)
    (hvf2_int : Integrable (fun v ↦ f₂ (t₁, t₂, x) v • v))
    (hvfS2_int : Integrable (fun v ↦ fStar₂ (t₁, t₂, x) v • v))
    (hvf2_0 : ∫ v, f₂ (t₁, t₂, x) v • v = 0) (hvfS2_0 : ∫ v, fStar₂ (t₁, t₂, x) v • v = 0)
    (hmom1_t1 : ∀ β : Fin d, ∀ᶠ s in 𝓝 t₁, ∫ v, v β * f₁ (s, t₂, x) v = 0)
    (hstress_x : ∀ α β : Fin d, ∀ᶠ y in 𝓝 x, ∫ v, v α * v β * f₁ (t₁, t₂, y) v =
      nsStressTensor Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) u t₁ t₂ y α β)
    (hdt1_vf1 : ∀ β : Fin d, Integrable (fun v ↦ v β * dt1 (fun z ↦ f₁ z v) t₁ t₂ x))
    (hdx_v2f1 : ∀ α β : Fin d,
      Integrable (fun v ↦ v α * v β * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x))
    (hdt2_vf0 : ∀ β : Fin d,
      Integrable (fun v ↦ v β * dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hcomm_dt1_vf1 : ∀ β : Fin d,
      ∫ v, v β * dt1 (fun z ↦ f₁ z v) t₁ t₂ x = dt1 (fun z ↦ ∫ v, v β * f₁ z v) t₁ t₂ x)
    (hcomm_dx_v2f1 : ∀ α β : Fin d,
      ∫ v, v α * v β * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x =
        dxCoord α (fun z ↦ ∫ v, v α * v β * f₁ z v) t₁ t₂ x)
    (hcomm_dt2_vf0 : ∀ β : Fin d,
      ∫ v, v β * dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
        dt2 (fun z ↦ ∫ v, v β * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) (β : Fin d) :
    dt2 (fun z ↦ ρ z * u z β) t₁ t₂ x +
      divTensor (fun z α γ ↦
        nsStressTensor Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α γ)
        t₁ t₂ x β = 0 := by
  have hraw := ce_order2_momentum_raw τ₁ τ₂ hR ρ T u f₁ f₂ fStar₂ t₁ t₂ x hT_pos hT_t2
    hf2_eq hvf2_int hvfS2_int hvf2_0 hvfS2_0 hmom1_t1 hdt1_vf1 hdx_v2f1 hdt2_vf0
    hcomm_dt1_vf1 hcomm_dx_v2f1 hcomm_dt2_vf0 β
  rw [divTensor_apply, Finset.sum_congr rfl fun α _ ↦ dxCoord_congr_nhds α
    (F := fun z ↦ ∫ v, v α * v β * f₁ z v)
    (G := fun z ↦
      nsStressTensor Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α β)
    ((hstress_x α β).mono fun y hy ↦ by dsimp only; exact hy)] at hraw
  rwa [divTensor_apply]

/-- Raw order-`ε²` total energy equation (`_main.tex:2207-2218`). -/
theorem ce_order2_energy_raw {d : ℕ} (split : EnergySplit) (τ₁ τ₂ : ℝ) {R : ℝ} (hR : 0 < R)
    (Cᵥ : ℝ) (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ g₁ f₂ g₂ fStar₂ gStar₂ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hT_pos : 0 < T (t₁, t₂, x)) (hT_t2 : DifferentiableAt ℝ (fun s ↦ T (t₁, s, x)) t₂)
    (hf2_eq : ∀ v,
      ceOrder2Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ f₂ fStar₂ t₁ t₂ x v)
    (hg2_eq : ∀ v,
      ceOrder2Eq τ₁ τ₂ (fun z w ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) g₁ g₂ gStar₂ t₁ t₂ x v)
    (he2_int : Integrable (energyIntegrand split (f₂ (t₁, t₂, x)) (g₂ (t₁, t₂, x))))
    (heS2_int : Integrable (energyIntegrand split (fStar₂ (t₁, t₂, x)) (gStar₂ (t₁, t₂, x))))
    (he2_0 : ∫ v, energyIntegrand split (f₂ (t₁, t₂, x)) (g₂ (t₁, t₂, x)) v = 0)
    (heS2_0 : ∫ v, energyIntegrand split (fStar₂ (t₁, t₂, x)) (gStar₂ (t₁, t₂, x)) v = 0)
    (hen1_t1 : ∀ᶠ s in 𝓝 t₁, ∫ v, energyIntegrand split (f₁ (s, t₂, x)) (g₁ (s, t₂, x)) v = 0)
    (hdt1_e1 : Integrable (fun v ↦ energyIntegrand split
      (fun w ↦ dt1 (fun z ↦ f₁ z w) t₁ t₂ x) (fun w ↦ dt1 (fun z ↦ g₁ z w) t₁ t₂ x) v))
    (hdx_e1 : ∀ α : Fin d, Integrable (fun v ↦ v α * energyIntegrand split
      (fun w ↦ dxCoord α (fun z ↦ f₁ z w) t₁ t₂ x)
      (fun w ↦ dxCoord α (fun z ↦ g₁ z w) t₁ t₂ x) v))
    (hdt2_e0 : Integrable (fun v ↦ energyIntegrand split
      (fun w ↦ dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
      (fun w ↦ dt2 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v))
    (hcomm_dt1_e1 : ∫ v, energyIntegrand split
        (fun w ↦ dt1 (fun z ↦ f₁ z w) t₁ t₂ x) (fun w ↦ dt1 (fun z ↦ g₁ z w) t₁ t₂ x) v =
      dt1 (fun z ↦ ∫ v, energyIntegrand split (f₁ z) (g₁ z) v) t₁ t₂ x)
    (hcomm_dx_e1 : ∀ α : Fin d, ∫ v, v α * energyIntegrand split
        (fun w ↦ dxCoord α (fun z ↦ f₁ z w) t₁ t₂ x)
        (fun w ↦ dxCoord α (fun z ↦ g₁ z w) t₁ t₂ x) v =
      dxCoord α (fun z ↦ ∫ v, (energyFluxIntegrand split (f₁ z) (g₁ z) v) α) t₁ t₂ x)
    (hcomm_dt2_e0 : ∫ v, energyIntegrand split
        (fun w ↦ dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dt2 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      dt2 (fun z ↦ ∫ v, energyIntegrand split
        (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x) :
    dt2 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x +
      divVec (fun z α ↦ ∫ v, (energyFluxIntegrand split (f₁ z) (g₁ z) v) α) t₁ t₂ x = 0 := by
  have hT_nhds : ∀ᶠ s in 𝓝 t₂, 0 < T (t₁, s, x) :=
    hT_t2.continuousAt.eventually (Ioi_mem_nhds hT_pos)
  have heq : ∀ v, (energyIntegrand split
        (fun w ↦ dt1 (fun z ↦ f₁ z w) t₁ t₂ x) (fun w ↦ dt1 (fun z ↦ g₁ z w) t₁ t₂ x) v +
      energyIntegrand split
        (fun w ↦ dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dt2 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v) +
      ∑ α : Fin d, v α * energyIntegrand split
        (fun w ↦ dxCoord α (fun z ↦ f₁ z w) t₁ t₂ x)
        (fun w ↦ dxCoord α (fun z ↦ g₁ z w) t₁ t₂ x) v =
      -(1 / τ₁) * energyIntegrand split (f₂ (t₁, t₂, x)) (g₂ (t₁, t₂, x)) v +
      (1 / τ₁ - 1 / τ₂) * energyIntegrand split (fStar₂ (t₁, t₂, x)) (gStar₂ (t₁, t₂, x)) v :=
    fun v ↦ by
      have hf := (ceOrder2Eq_def _ _ _ _ _ _ _ _ _ _).mp (hf2_eq v)
      have hg := (ceOrder2Eq_def _ _ _ _ _ _ _ _ _ _).mp (hg2_eq v)
      rw [dirDeriv_apply] at hf hg
      cases split <;>
        simp only [energyIntegrand_totalEnergy, energyIntegrand_internalNonTranslational]
      · linarith
      · have hmul := congr_arg ((1 / 2 : ℝ) * ‖v‖ ^ 2 * ·) hf
        dsimp only at hmul; rw [mul_add, mul_add, Finset.mul_sum] at hmul
        have hsw : ∑ α : Fin d, v α * (dxCoord α (fun z ↦ g₁ z v) t₁ t₂ x +
              (1 / 2 : ℝ) * ‖v‖ ^ 2 * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x) =
            (∑ α : Fin d, v α * dxCoord α (fun z ↦ g₁ z v) t₁ t₂ x) +
            ∑ α : Fin d, (1 / 2 : ℝ) * ‖v‖ ^ 2 * (v α * dxCoord α (fun z ↦ f₁ z v) t₁ t₂ x) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
        linarith
  have hsum := integral_balance_eq_zero τ₁ τ₂ (hdt1_e1.add hdt2_e0) hdx_e1 he2_int heS2_int
    he2_0 heS2_0 heq
  dsimp only [Pi.add_apply] at hsum
  rw [integral_add hdt1_e1 hdt2_e0, hcomm_dt1_e1, hcomm_dt2_e0] at hsum
  simp_rw [hcomm_dx_e1] at hsum
  have h1 : dt1 (fun z ↦ ∫ v, energyIntegrand split (f₁ z) (g₁ z) v) t₁ t₂ x = 0 := by
    rw [dt1_congr_nhds (F := fun z ↦ ∫ v, energyIntegrand split (f₁ z) (g₁ z) v)
      (G := fun _ ↦ (0 : ℝ)) hen1_t1, dt1_const]
  have h2 : dt2 (fun z ↦ ∫ v, energyIntegrand split
      (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x =
      dt2 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x :=
    dt2_congr_nhds (G := fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) (hT_nhds.mono fun s hs ↦ by
      dsimp only
      exact integral_energyIntegrand_eq split d (ρ (t₁, s, x)) (u (t₁, s, x)) hR Cᵥ hs)
  rw [h1, h2, zero_add] at hsum; rwa [divVec_apply]

/-- Order-`ε²` NSF energy equation `∂_{t₂} E + ∇·q_NSF = 0` (`_main.tex:2332-2335`). -/
theorem ce_order2_energy {d : ℕ} (split : EnergySplit) (Pr τ₁ τ₂ : ℝ) {R Cᵥ : ℝ}
    (hR : 0 < R) (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ g₁ f₂ g₂ fStar₂ gStar₂ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hT_pos : 0 < T (t₁, t₂, x)) (hT_t2 : DifferentiableAt ℝ (fun s ↦ T (t₁, s, x)) t₂)
    (hf2_eq : ∀ v,
      ceOrder2Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ f₂ fStar₂ t₁ t₂ x v)
    (hg2_eq : ∀ v,
      ceOrder2Eq τ₁ τ₂ (fun z w ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) g₁ g₂ gStar₂ t₁ t₂ x v)
    (he2_int : Integrable (energyIntegrand split (f₂ (t₁, t₂, x)) (g₂ (t₁, t₂, x))))
    (heS2_int : Integrable (energyIntegrand split (fStar₂ (t₁, t₂, x)) (gStar₂ (t₁, t₂, x))))
    (he2_0 : ∫ v, energyIntegrand split (f₂ (t₁, t₂, x)) (g₂ (t₁, t₂, x)) v = 0)
    (heS2_0 : ∫ v, energyIntegrand split (fStar₂ (t₁, t₂, x)) (gStar₂ (t₁, t₂, x)) v = 0)
    (hen1_t1 : ∀ᶠ s in 𝓝 t₁, ∫ v, energyIntegrand split (f₁ (s, t₂, x)) (g₁ (s, t₂, x)) v = 0)
    (hflux_x : ∀ α : Fin d, ∀ᶠ y in 𝓝 x,
      ∫ v, (energyFluxIntegrand split (f₁ (t₁, t₂, y)) (g₁ (t₁, t₂, y)) v) α =
        nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) T u t₁ t₂ y α)
    (hdt1_e1 : Integrable (fun v ↦ energyIntegrand split
      (fun w ↦ dt1 (fun z ↦ f₁ z w) t₁ t₂ x) (fun w ↦ dt1 (fun z ↦ g₁ z w) t₁ t₂ x) v))
    (hdx_e1 : ∀ α : Fin d, Integrable (fun v ↦ v α * energyIntegrand split
      (fun w ↦ dxCoord α (fun z ↦ f₁ z w) t₁ t₂ x)
      (fun w ↦ dxCoord α (fun z ↦ g₁ z w) t₁ t₂ x) v))
    (hdt2_e0 : Integrable (fun v ↦ energyIntegrand split
      (fun w ↦ dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
      (fun w ↦ dt2 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v))
    (hcomm_dt1_e1 : ∫ v, energyIntegrand split
        (fun w ↦ dt1 (fun z ↦ f₁ z w) t₁ t₂ x) (fun w ↦ dt1 (fun z ↦ g₁ z w) t₁ t₂ x) v =
      dt1 (fun z ↦ ∫ v, energyIntegrand split (f₁ z) (g₁ z) v) t₁ t₂ x)
    (hcomm_dx_e1 : ∀ α : Fin d, ∫ v, v α * energyIntegrand split
        (fun w ↦ dxCoord α (fun z ↦ f₁ z w) t₁ t₂ x)
        (fun w ↦ dxCoord α (fun z ↦ g₁ z w) t₁ t₂ x) v =
      dxCoord α (fun z ↦ ∫ v, (energyFluxIntegrand split (f₁ z) (g₁ z) v) α) t₁ t₂ x)
    (hcomm_dt2_e0 : ∫ v, energyIntegrand split
        (fun w ↦ dt2 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dt2 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      dt2 (fun z ↦ ∫ v, energyIntegrand split
        (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x) :
    dt2 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x +
      divVec (fun z α ↦
        nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) T u z.1 z.2.1 z.2.2 α)
        t₁ t₂ x = 0 := by
  have hraw := ce_order2_energy_raw split τ₁ τ₂ hR Cᵥ ρ T u f₁ g₁ f₂ g₂ fStar₂ gStar₂ t₁ t₂ x
    hT_pos hT_t2 hf2_eq hg2_eq he2_int heS2_int he2_0 heS2_0 hen1_t1 hdt1_e1 hdx_e1 hdt2_e0
    hcomm_dt1_e1 hcomm_dx_e1 hcomm_dt2_e0
  rw [divVec_apply, Finset.sum_congr rfl fun α _ ↦ dxCoord_congr_nhds α
    (F := fun z ↦ ∫ v, (energyFluxIntegrand split (f₁ z) (g₁ z) v) α)
    (G := fun z ↦
      nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) T u z.1 z.2.1 z.2.2 α)
    ((hflux_x α).mono fun y hy ↦ by dsimp only; exact hy)] at hraw
  rwa [divVec_apply]

/-- Truncated Chapman--Enskog compressible Navier--Stokes--Fourier system
(`_main.tex:2366-2384`), combining `EulerOrder1 + ε * NSFOrder2` with `∂_t = ∂_{t₁} + ε ∂_{t₂}`. -/
theorem ce_truncated_nsf_system {d : ℕ} (Pr τ₁ τ₂ R Cᵥ t ε : ℝ)
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hc2 : IsCESpacetimeC2 ρ T u t (ε * t) x)
    (Dρ : ℝ × ℝ →L[ℝ] ℝ) (Du : Fin d → ℝ × ℝ →L[ℝ] ℝ) (DE : ℝ × ℝ →L[ℝ] ℝ)
    (hDρ : HasFDerivAt (fun p : ℝ × ℝ ↦ ρ (p.1, p.2, x)) Dρ (t, ε * t))
    (hDu : ∀ β : Fin d, HasFDerivAt (fun p : ℝ × ℝ ↦ ρ (p.1, p.2, x) * u (p.1, p.2, x) β)
      (Du β) (t, ε * t))
    (hDE : HasFDerivAt
      (fun p : ℝ × ℝ ↦ totalEnergy (ρ (p.1, p.2, x)) Cᵥ (T (p.1, p.2, x)) (u (p.1, p.2, x)))
      DE (t, ε * t))
    (hdiff_stress : ∀ α γ : Fin d, DifferentiableAt ℝ (fun y ↦
      nsStressTensor Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) u t (ε * t) y α γ) x)
    (hdiff_qF : ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦
      fourierHeatFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) T t (ε * t) y α) x)
    (hdiff_qH : ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦
      viscousHeatingVec Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) u t (ε * t) y α) x)
    (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t (ε * t) x)
    (hnsf : SatisfiesNSFOrder2 Pr τ₁ τ₂ R Cᵥ ρ T u t (ε * t) x) :
    (deriv (fun s ↦ ρ (s, ε * s, x)) t +
        divVec (fun z α ↦ ρ z * u z α) t (ε * t) x = 0) ∧
    (∀ β : Fin d, deriv (fun s ↦ ρ (s, ε * s, x) * u (s, ε * s, x) β) t +
      divTensor (fun z α γ ↦ ρ z * u z α * u z γ +
        pressure (ρ z) R (T z) * (if α = γ then 1 else 0) +
        ε * nsStressTensor Pr τ₁ τ₂ R Cᵥ
          (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α γ)
        t (ε * t) x β = 0) ∧
    (deriv (fun s ↦ totalEnergy (ρ (s, ε * s, x)) Cᵥ (T (s, ε * s, x)) (u (s, ε * s, x))) t +
      divVec (fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α +
        ε * fourierHeatFlux Pr τ₁ τ₂ R Cᵥ
          (fun w ↦ pressure (ρ w) R (T w)) T z.1 z.2.1 z.2.2 α +
        ε * viscousHeatingVec Pr τ₁ τ₂ R Cᵥ
          (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α)
        t (ε * t) x = 0) := by
  have hc1 := hc2.c1
  rcases hnsf with ⟨hnsf_c, hnsf_m, hnsf_e⟩
  refine ⟨?_, fun β ↦ ?_, ?_⟩
  · have ht := deriv_twoScale_time hDρ
    rw [smul_eq_mul, hnsf_c, mul_zero, add_zero] at ht; rw [ht]; exact heul.continuity
  · have ht := deriv_twoScale_time (F := fun z ↦ ρ z * u z β) (hDu β)
    have hm1 := heul.momentum β
    have hm2 := hnsf_m β
    have hA : ∀ α γ : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (t, ε * t, y) * u (t, ε * t, y) α *
        u (t, ε * t, y) γ + pressure (ρ (t, ε * t, y)) R (T (t, ε * t, y)) *
          (if α = γ then (1 : ℝ) else 0)) x := fun α γ ↦
      ((hc1.diff_x_rho.mul (hc1.diff_x_uCoord α)).mul (hc1.diff_x_uCoord γ)).add
        ((hc1.diff_x_pressure R).mul_const _)
    rw [divTensor_add hA (fun α γ ↦ (hdiff_stress α γ).const_mul ε) β,
      divTensor_const_mul ε hdiff_stress β, ht, smul_eq_mul]
    calc dt1 (fun z ↦ ρ z * u z β) t (ε * t) x + ε * dt2 (fun z ↦ ρ z * u z β) t (ε * t) x +
          ((divTensor (fun z α γ ↦ ρ z * u z α * u z γ + pressure (ρ z) R (T z) *
              (if α = γ then 1 else 0)) t (ε * t) x) β +
            ε * (divTensor (fun z α γ ↦ nsStressTensor Pr τ₁ τ₂ R Cᵥ
              (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α γ) t (ε * t) x) β)
        = (dt1 (fun z ↦ ρ z * u z β) t (ε * t) x +
            (divTensor (fun z α γ ↦ ρ z * u z α * u z γ + pressure (ρ z) R (T z) *
              (if α = γ then 1 else 0)) t (ε * t) x) β) +
          ε * (dt2 (fun z ↦ ρ z * u z β) t (ε * t) x +
            (divTensor (fun z α γ ↦ nsStressTensor Pr τ₁ τ₂ R Cᵥ
              (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α γ) t (ε * t) x) β) := by
          ring
      _ = 0 + ε * 0 := by rw [hm1, hm2]
      _ = 0 := by ring
  · have ht := deriv_twoScale_time (F := fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) hDE
    have he1 := heul.energy
    have hA : ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦
        (totalEnergy (ρ (t, ε * t, y)) Cᵥ (T (t, ε * t, y)) (u (t, ε * t, y)) +
          pressure (ρ (t, ε * t, y)) R (T (t, ε * t, y))) * u (t, ε * t, y) α) x := fun α ↦
      ((hc1.diff_x_totalEnergy Cᵥ).add (hc1.diff_x_pressure R)).mul (hc1.diff_x_uCoord α)
    have hB : ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦
        nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) T u t (ε * t) y α) x :=
      fun α ↦ by
        rw [show (fun y ↦ nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w))
              T u t (ε * t) y α) = fun y ↦
              fourierHeatFlux Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) T t (ε * t) y α +
              viscousHeatingVec Pr τ₁ τ₂ R Cᵥ (fun w ↦ pressure (ρ w) R (T w)) u t (ε * t) y α
            from funext fun y ↦ nsfEnergyFlux_apply ..]
        exact (hdiff_qF α).add (hdiff_qH α)
    rw [show (fun z α ↦
          (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α +
          ε * fourierHeatFlux Pr τ₁ τ₂ R Cᵥ
            (fun w ↦ pressure (ρ w) R (T w)) T z.1 z.2.1 z.2.2 α +
          ε * viscousHeatingVec Pr τ₁ τ₂ R Cᵥ
            (fun w ↦ pressure (ρ w) R (T w)) u z.1 z.2.1 z.2.2 α) =
        fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α +
          ε * nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ
            (fun w ↦ pressure (ρ w) R (T w)) T u z.1 z.2.1 z.2.2 α from
        funext fun z ↦ funext fun α ↦ by rw [nsfEnergyFlux_apply]; ring,
      divVec_add hA (fun α ↦ (hB α).const_mul ε), divVec_const_mul ε hB, ht, smul_eq_mul]
    calc dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t (ε * t) x +
          ε * dt2 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t (ε * t) x +
          (divVec (fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
              u z α) t (ε * t) x +
            ε * divVec (fun z α ↦ nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ
              (fun w ↦ pressure (ρ w) R (T w)) T u z.1 z.2.1 z.2.2 α) t (ε * t) x)
        = (dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t (ε * t) x +
            divVec (fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
              u z α) t (ε * t) x) +
          ε * (dt2 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t (ε * t) x +
            divVec (fun z α ↦ nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ
              (fun w ↦ pressure (ρ w) R (T w)) T u z.1 z.2.1 z.2.2 α) t (ε * t) x) := by ring
      _ = 0 + ε * 0 := by rw [he1, hnsf_e]
      _ = 0 := by ring

end Papers.arxiv_2510_04197
