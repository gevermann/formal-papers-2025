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
public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogDiscreteProducers
public import Papers.arxiv_2510_04197.ChapmanEnskogDiscreteShear
public import Papers.arxiv_2510_04197.ChapmanEnskogEuler
public import Papers.arxiv_2510_04197.ChapmanEnskogTransport
public import Papers.arxiv_2510_04197.DiscreteQuasiEq
public import Papers.arxiv_2510_04197.Model
public import Papers.arxiv_2510_04197.QuadratureLattices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_04197.ChapmanEnskogDiscrete
import Papers.arxiv_2510_04197.GradHermiteEquilibria

/-!
# Joint Non-Vacuity Witnesses for Discrete Table-1 Hydrodynamic Consistency

Unconditional non-degenerate joint-hypothesis witnesses for `disc_table1_ce_order1_euler` and
`disc_table1_ce_nsf_fluxes` (`arXiv:2510.04197v2`, Section 2.3.3--2.3.4 `_main.tex:791-1056`,
Appendix B `_main.tex:1889-2365`, Appendix E `_main.tex:2655-2716`), building on
`ChapmanEnskogDiscreteProducers` and `ChapmanEnskogDiscreteShear`:

- `disc_table1_ce_d2q16_totalEnergy_joint_witness`: concrete 2D steady shear/thermal flow
  instantiating both `disc_table1_ce_order1_euler` and `disc_table1_ce_nsf_fluxes` on
  `d2q16Nodes` under `.totalEnergy` for both `Pr = 1 / 2 < 1` (`τ₁ = 1, τ₂ = 2`) and
  `Pr = 2 > 1` (`τ₁ = 1, τ₂ = 2`) with non-zero perturbations and fluxes.
- `disc_table1_ce_d2q25_internalNonTranslational_joint_witness`: concrete 2D steady
  shear/thermal flow instantiating both `disc_table1_ce_order1_euler` and
  `disc_table1_ce_nsf_fluxes` on `d2q25Nodes` under `.internalNonTranslational` for both
  `Pr = 1 / 2 < 1` (`τ₁ = 1, τ₂ = 2`) and `Pr = 2 > 1` (`τ₁ = 1, τ₂ = 2`) with non-zero
  perturbations and fluxes.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_04197

/-- Joint non-vacuity witness instantiating both `disc_table1_ce_order1_euler` and
`disc_table1_ce_nsf_fluxes` on `d2q16Nodes` under `.totalEnergy` for both `Pr = 1 / 2 < 1`
(`τ₁ = 1, τ₂ = 2`) and `Pr = 2 > 1` (`τ₁ = 1, τ₂ = 2`) with non-zero perturbations and
non-vanishing shear stress, Fourier heat flux, and NSF energy flux. -/
theorem disc_table1_ce_d2q16_totalEnergy_joint_witness :
    let v := d2q16Nodes
    let ρ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (2 + z.2.2 1)⁻¹
    let u : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z.2.2 1, 0]
    let T : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 + z.2.2 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    let pField : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ pressure (ρ z) 1 (T z)
    let f₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun z ↦ eqGradPop 3 v d2q16Weights (ρ z) (u z) 1 (T z) 1
    let g₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun z ↦ gEqGradPop .totalEnergy 2 v d2q16Weights (ρ z) (u z) 1 2 (T z) 1
    let Sf : Fin 16 → ℝ := fun i ↦ dt1 (fun z ↦ f₀ z i) 0 0 x₀ +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ f₀ z i) 0 0 x₀
    let fStarLt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ := fun _ _ ↦ 0
    let gStarLt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun _ ↦ latticeGradPop23 2 v d2q16Weights ![0, -6] 0 0
    let fLt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun z i ↦ -(dt1 (fun w ↦ f₀ w i) z.1 z.2.1 z.2.2 +
        ∑ α : Fin 2, v i α * dxCoord α (fun w ↦ f₀ w i) z.1 z.2.1 z.2.2) +
        (1 - 1 / 2 : ℝ) * fStarLt z i
    let gLt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun z i ↦ -(dt1 (fun w ↦ g₀ w i) z.1 z.2.1 z.2.2 +
        ∑ α : Fin 2, v i α * dxCoord α (fun w ↦ g₀ w i) z.1 z.2.1 z.2.2) +
        (1 - 1 / 2 : ℝ) * gStarLt z i
    let fStarGt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun _ ↦ latticeGradPop23 3 v d2q16Weights 0 (fun α β ↦ -2 * discM2 v Sf α β) 0
    let gStarGt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun _ ↦ latticeGradPop23 2 v d2q16Weights
        (fun α ↦ -2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α) 0 0
    let fGt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun z i ↦ -(dt1 (fun w ↦ f₀ w i) z.1 z.2.1 z.2.2 +
        ∑ α : Fin 2, v i α * dxCoord α (fun w ↦ f₀ w i) z.1 z.2.1 z.2.2) +
        (1 - 1 / 2 : ℝ) * fStarGt z i
    let gGt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 16 → ℝ :=
      fun z i ↦ -(dt1 (fun w ↦ g₀ w i) z.1 z.2.1 z.2.2 +
        ∑ α : Fin 2, v i α * dxCoord α (fun w ↦ g₀ w i) z.1 z.2.1 z.2.2) +
        (1 - 1 / 2 : ℝ) * gStarGt z i
    IsCESpacetimeC1 ρ T u 0 0 x₀ ∧
    SatisfiesEulerOrder1 1 2 ρ T u 0 0 x₀ ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
    prandtlFromTimes (1 / 2) 1 2 = 1 / 2 ∧ prandtlFromTimes 2 1 2 = 2 ∧
    HasDiscTable1Moments .totalEnergy (1 / 2) v (u (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fLt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gLt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarLt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarLt (0, 0, x₀)) ∧
    HasDiscConservedMoments .totalEnergy (ρ (0, 0, x₀)) (u (0, 0, x₀))
      (totalEnergy (ρ (0, 0, x₀)) 2 (T (0, 0, x₀)) (u (0, 0, x₀))) v
      (f₀ (0, 0, x₀) + (1 : ℝ) • fLt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gLt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarLt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarLt (0, 0, x₀)) ∧
    (∀ α β : Fin 2, discM2 v (fLt (0, 0, x₀)) α β =
      nsStressTensor (1 / 2) 1 2 1 2 pField u 0 0 x₀ α β) ∧
    (∀ β : Fin 2, discHeatFlux .totalEnergy v (u (0, 0, x₀)) (fLt (0, 0, x₀)) (gLt (0, 0, x₀)) β =
      fourierHeatFlux (1 / 2) 1 2 1 2 pField T 0 0 x₀ β) ∧
    (∀ β : Fin 2, discEnergyFlux .totalEnergy v (fLt (0, 0, x₀)) (gLt (0, 0, x₀)) β =
      nsfEnergyFlux (1 / 2) 1 2 1 2 pField T u 0 0 x₀ β) ∧
    fLt (0, 0, x₀) ≠ 0 ∧ gLt (0, 0, x₀) ≠ 0 ∧
    nsStressTensor (1 / 2) 1 2 1 2 pField u 0 0 x₀ 0 1 ≠ 0 ∧
    fourierHeatFlux (1 / 2) 1 2 1 2 pField T 0 0 x₀ 1 ≠ 0 ∧
    nsfEnergyFlux (1 / 2) 1 2 1 2 pField T u 0 0 x₀ 1 ≠ 0 ∧
    HasDiscTable1Moments .totalEnergy 2 v (u (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fGt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gGt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarGt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarGt (0, 0, x₀)) ∧
    HasDiscConservedMoments .totalEnergy (ρ (0, 0, x₀)) (u (0, 0, x₀))
      (totalEnergy (ρ (0, 0, x₀)) 2 (T (0, 0, x₀)) (u (0, 0, x₀))) v
      (f₀ (0, 0, x₀) + (1 : ℝ) • fGt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gGt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarGt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarGt (0, 0, x₀)) ∧
    (∀ α β : Fin 2, discM2 v (fGt (0, 0, x₀)) α β =
      nsStressTensor 2 1 2 1 2 pField u 0 0 x₀ α β) ∧
    (∀ β : Fin 2, discHeatFlux .totalEnergy v (u (0, 0, x₀)) (fGt (0, 0, x₀)) (gGt (0, 0, x₀)) β =
      fourierHeatFlux 2 1 2 1 2 pField T 0 0 x₀ β) ∧
    (∀ β : Fin 2, discEnergyFlux .totalEnergy v (fGt (0, 0, x₀)) (gGt (0, 0, x₀)) β =
      nsfEnergyFlux 2 1 2 1 2 pField T u 0 0 x₀ β) ∧
    fGt (0, 0, x₀) ≠ 0 ∧ gGt (0, 0, x₀) ≠ 0 ∧
    nsStressTensor 2 1 2 1 2 pField u 0 0 x₀ 0 1 ≠ 0 ∧
    fourierHeatFlux 2 1 2 1 2 pField T 0 0 x₀ 1 ≠ 0 ∧
    nsfEnergyFlux 2 1 2 1 2 pField T u 0 0 x₀ 1 ≠ 0 := by
  intro v ρ u T x₀ pField f₀ g₀ Sf fStarLt gStarLt fLt gLt fStarGt gStarGt fGt gGt
  let Sg : Fin 16 → ℝ := fun i ↦ dt1 (fun z ↦ g₀ z i) 0 0 x₀ +
    ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ g₀ z i) 0 0 x₀
  have hf0_dep : ∀ z w, z.2.2 1 = w.2.2 1 → f₀ z = f₀ w := fun z w h ↦ by
    have hρ : ρ z = ρ w := congrArg (fun a ↦ (2 + a)⁻¹) h
    have hT : T z = T w := congrArg (fun a ↦ 2 + a) h
    have hu : u z = u w := by ext α; fin_cases α <;> simp [u, h]
    ext i; dsimp only [f₀]; rw [hρ, hT, hu]
  have hg0_dep : ∀ z w, z.2.2 1 = w.2.2 1 → g₀ z = g₀ w := fun z w h ↦ by
    have hρ : ρ z = ρ w := congrArg (fun a ↦ (2 + a)⁻¹) h
    have hT : T z = T w := congrArg (fun a ↦ 2 + a) h
    have hu : u z = u w := by ext α; fin_cases α <;> simp [u, h]
    ext i; dsimp only [g₀]; rw [hρ, hT, hu]
  have hf0_x : ∀ i : Fin 16, DifferentiableAt ℝ (fun y ↦ f₀ (0, 0, y) i) x₀ := fun i ↦ by
    simpa only [f₀, eqGradPop_apply, one_mul] using
      differentiableAt_gradHermiteExpansion_of_moments (N := 3) 1 d2q16Weights
        (fun y k idx ↦ eqMomentTensor 2 (ρ (0, 0, y)) (u (0, 0, y)) 1 (T (0, 0, y)) k idx)
        (fun k hk idx ↦ shear_eqMomentTensor_diff (by omega) idx) v i
  have hg0_x : ∀ i : Fin 16, DifferentiableAt ℝ (fun y ↦ g₀ (0, 0, y) i) x₀ := fun i ↦ by
    simpa only [g₀, gEqGradPop_apply, one_mul] using
      differentiableAt_gradHermiteExpansion_of_moments 1 d2q16Weights
        (fun y k idx ↦ gEqMomentTensor .totalEnergy 2 (ρ (0, 0, y)) (u (0, 0, y))
          1 2 (T (0, 0, y)) k idx)
        (fun k hk idx ↦ shear_gEqMomentTensor_diff .totalEnergy hk idx) v i
  have heqm_pos : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < 2 + y 1 →
      HasEquilibriumQuadMoments .totalEnergy v (ρ (0, 0, y)) (u (0, 0, y)) 1 2 (T (0, 0, y))
        (f₀ (0, 0, y)) (g₀ (0, 0, y)) := fun y hy ↦ by
    simpa only [d2q16ScaledNodes_one] using hasEquilibriumQuadMoments_d2q16_totalEnergy
      (ρ (0, 0, y)) (u (0, 0, y)) one_pos 2 hy one_pos
  obtain ⟨hf0_t1, hg0_t1, heqm_t1, heqm_x, hm0Sf, hm1Sf, hm2Sf, _, henSf, hflxSf⟩ :=
    shear_streaming_moments .totalEnergy v f₀ g₀ hf0_dep hg0_dep hf0_x hg0_x heqm_pos
  have hm0Sf : discM0 Sf = 0 := hm0Sf
  have hm1Sf : discM1 v Sf = 0 := hm1Sf
  have hm2Sf : ∀ α β : Fin 2, discM2 v Sf α β = if α = β then 0 else 1 := hm2Sf
  have henSf : discEnergy .totalEnergy v Sf Sg = 0 := henSf
  have hflxSf : ∀ β : Fin 2,
      discEnergyFlux .totalEnergy v Sf Sg β = if β = 1 then 7 / 2 else 0 := hflxSf
  -- Pr = 1/2 < 1 (`τ₁ = 1, τ₂ = 2`)
  obtain ⟨hgSL0, hgSL1, hgSL2, -⟩ :=
    d2q16_latticeGradPop23_moments (N := 2) le_rfl (by decide) ![0, -6]
      (m2 := 0) (fun _ _ ↦ rfl) 0
  have hgSL0 : discM0 (gStarLt (0, 0, x₀)) = 0 := hgSL0
  have hgSL1 : ∀ α : Fin 2, discM1 v (gStarLt (0, 0, x₀)) α = ![0, -6] α := hgSL1
  have hgSL2 : ∀ α β : Fin 2, discM2 v (gStarLt (0, 0, x₀)) α β = 0 := hgSL2
  have hfLt_eq : ∀ i, fLt (0, 0, x₀) i = -Sf i := fun i ↦ by dsimp only [fLt, fStarLt, Sf]; ring
  have hgLt_eq : ∀ i, gLt (0, 0, x₀) i = -Sg i + (1 / 2 : ℝ) * gStarLt (0, 0, x₀) i :=
    fun i ↦ by dsimp only [gLt, Sg]; ring
  have hm2fLt : ∀ α β, discM2 v (fLt (0, 0, x₀)) α β = if α = β then 0 else -1 := fun α β ↦ by
    rw [discM2_def]; simp_rw [hfLt_eq, mul_neg, Finset.sum_neg_distrib, ← discM2_def, hm2Sf]
    split_ifs <;> ring
  have hm1gLt : ∀ α, discM1 v (gLt (0, 0, x₀)) α = if α = 1 then -13 / 2 else 0 := fun α ↦ by
    rw [discM1_apply]; simp_rw [hgLt_eq, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_left_comm (v _ α) (1 / 2 : ℝ), ← Finset.mul_sum, ← discM1_apply,
      show discM1 v Sg α = if α = 1 then 7 / 2 else 0 from by
        simpa only [discEnergyFlux_totalEnergy_apply] using hflxSf α, hgSL1 α]
    fin_cases α <;> norm_num
  have htab_lt : HasDiscTable1Moments .totalEnergy (1 / 2) v (u (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fLt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gLt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarLt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarLt (0, 0, x₀)) := by
    refine table1_of_zero_eq .totalEnergy (1 / 2) 1 v _ _ _ _ _ _ _ ?_
    rw [ite_eq_left_iff.mpr (by norm_num)]
    refine ⟨⟨by simp [fStarLt, discM0_def], by ext α; simp [fStarLt, discM1_apply],
        fun α β ↦ by simp [fStarLt, discM2_def], fun α β γ ↦ by simp [fStarLt, discM3_def]⟩,
      ⟨hgSL0, fun α ↦ ?_, hgSL2⟩⟩
    rw [hgSL1 α, hm1gLt α, Fin.sum_univ_two, hm2fLt 0 α, hm2fLt 1 α, shearU_coord, shearU_coord,
      shearX0_coord1]
    fin_cases α <;> norm_num
  have hm0_lt : discM0 (fLt (0, 0, x₀)) = 0 := by
    simp_rw [discM0_def, hfLt_eq, Finset.sum_neg_distrib, ← discM0_def, hm0Sf, neg_zero]
  have hm1_lt : discM1 v (fLt (0, 0, x₀)) = 0 := by
    ext α; have hα := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w α) hm1Sf
    simp_rw [discM1_apply, hfLt_eq, mul_neg, Finset.sum_neg_distrib, ← discM1_apply]
    simpa [PiLp.zero_apply] using congrArg Neg.neg hα
  have he_lt : discEnergy .totalEnergy v (fLt (0, 0, x₀)) (gLt (0, 0, x₀)) = 0 := by
    rw [discEnergy_totalEnergy, discM0_def]
    simp_rw [hgLt_eq, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← discM0_def, hgSL0, show discM0 Sg = 0 by simpa [discEnergy_totalEnergy] using henSf]
    ring
  obtain ⟨heul, hcons_lt, hm2_lt, hq_lt, hflx_lt, hfLt_ne, hne_s_lt, hne_qf_lt, hne_flux_lt⟩ :=
    shear_ce_branch .totalEnergy v f₀ g₀ fStarLt gStarLt fLt gLt (1 / 2) 1 2 one_pos
      (by norm_num) (fun h ↦ by norm_num at h) hf0_t1 hf0_x hg0_t1 hg0_x heqm_t1 heqm_x
      (fun i ↦ by dsimp only [fLt, fStarLt]; ring) (fun i ↦ by dsimp only [gLt]; ring)
      htab_lt hm0_lt hm1_lt he_lt
  have hgLt_ne : gLt (0, 0, x₀) ≠ 0 := fun h ↦ by
    have hz : discEnergyFlux .totalEnergy v (fLt (0, 0, x₀)) (gLt (0, 0, x₀)) 1 = 0 := by
      simp [discEnergyFlux_totalEnergy_apply, discM1_apply, h]
    rw [hflx_lt 1] at hz; exact hne_flux_lt hz
  -- Pr = 2 > 1 (`τ₁ = 1, τ₂ = 2`)
  obtain ⟨hfSG0, hfSG1, hfSG2, hfSG3⟩ := d2q16_latticeGradPop23_moments (N := 3) (by decide)
    le_rfl 0 (m2 := fun α β ↦ -2 * discM2 v Sf α β) (fun α β ↦ by rw [discM2_comm]) 0
  have hfSG0 : discM0 (fStarGt (0, 0, x₀)) = 0 := hfSG0
  have hfSG1 : ∀ α : Fin 2, discM1 v (fStarGt (0, 0, x₀)) α = 0 := hfSG1
  have hfSG2 : ∀ α β : Fin 2,
      discM2 v (fStarGt (0, 0, x₀)) α β = -2 * discM2 v Sf α β := hfSG2
  have hfSG3 : 3 = 3 → ∀ α β γ : Fin 2,
      discM3 v (fStarGt (0, 0, x₀)) α β γ = (1 / 2 : ℝ) * symmDelta3 0 α β γ := hfSG3
  obtain ⟨hgSG0, hgSG1, hgSG2, -⟩ := d2q16_latticeGradPop23_moments (N := 2) le_rfl (by decide)
    (fun α ↦ -2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α)
    (m2 := 0) (fun _ _ ↦ rfl) 0
  have hgSG0 : discM0 (gStarGt (0, 0, x₀)) = 0 := hgSG0
  have hgSG1 : ∀ α : Fin 2, discM1 v (gStarGt (0, 0, x₀)) α =
      -2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α := hgSG1
  have hgSG2 : ∀ α β : Fin 2, discM2 v (gStarGt (0, 0, x₀)) α β = 0 := hgSG2
  have hfGt_eq : ∀ i, fGt (0, 0, x₀) i = -Sf i + (1 / 2 : ℝ) * fStarGt (0, 0, x₀) i :=
    fun i ↦ by dsimp only [fGt, Sf]; ring
  have hgGt_eq : ∀ i, gGt (0, 0, x₀) i = -Sg i + (1 / 2 : ℝ) * gStarGt (0, 0, x₀) i :=
    fun i ↦ by dsimp only [gGt, Sg]; ring
  have hm2fGt : ∀ α β, discM2 v (fGt (0, 0, x₀)) α β = discM2 v (fStarGt (0, 0, x₀)) α β :=
    fun α β ↦ by
      rw [discM2_def]; simp_rw [hfGt_eq, mul_add, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, mul_left_comm (v _ α * v _ β) (1 / 2 : ℝ), ← Finset.mul_sum,
        ← discM2_def, hfSG2 α β]; ring
  have htab_gt : HasDiscTable1Moments .totalEnergy 2 v (u (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fGt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gGt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarGt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarGt (0, 0, x₀)) := by
    refine table1_of_zero_eq .totalEnergy 2 1 v _ _ _ _ _ _ _ ?_
    rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (by norm_num)]
    refine ⟨⟨hfSG0, by ext α; exact hfSG1 α, fun α β ↦ (hm2fGt α β).symm,
        fun α β γ ↦ by simp [hfSG3 rfl α β γ, symmDelta3_def]⟩,
      ⟨hgSG0, fun α ↦ by
        rw [hgSG1 α, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by rw [hm2fGt β α, hfSG2 β α]; ring, hgSG2⟩⟩
  have hm0_gt : discM0 (fGt (0, 0, x₀)) = 0 := by
    simp_rw [discM0_def, hfGt_eq, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← discM0_def, hm0Sf, hfSG0]; ring
  have hm1_gt : discM1 v (fGt (0, 0, x₀)) = 0 := by
    ext α; have hα := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w α) hm1Sf
    simp only [PiLp.zero_apply] at hα ⊢
    simp_rw [discM1_apply, hfGt_eq, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_left_comm (v _ α) (1 / 2 : ℝ), ← Finset.mul_sum,
      ← discM1_apply, hα, hfSG1 α]; norm_num
  have he_gt : discEnergy .totalEnergy v (fGt (0, 0, x₀)) (gGt (0, 0, x₀)) = 0 := by
    rw [discEnergy_totalEnergy, discM0_def]
    simp_rw [hgGt_eq, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← discM0_def, hgSG0, show discM0 Sg = 0 by simpa [discEnergy_totalEnergy] using henSf]
    ring
  obtain ⟨_, hcons_gt, hm2_gt, hq_gt, hflx_gt, hfGt_ne, hne_s_gt, hne_qf_gt, hne_flux_gt⟩ :=
    shear_ce_branch .totalEnergy v f₀ g₀ fStarGt gStarGt fGt gGt 2 1 2 one_pos (by norm_num)
      (fun h ↦ by norm_num at h) hf0_t1 hf0_x hg0_t1 hg0_x heqm_t1 heqm_x
      (fun i ↦ by dsimp only [fGt]; ring) (fun i ↦ by dsimp only [gGt]; ring)
      htab_gt hm0_gt hm1_gt he_gt
  have hgGt_ne : gGt (0, 0, x₀) ≠ 0 := fun h ↦ by
    have hz : discEnergyFlux .totalEnergy v (fGt (0, 0, x₀)) (gGt (0, 0, x₀)) 1 = 0 := by
      simp [discEnergyFlux_totalEnergy_apply, discM1_apply, h]
    rw [hflx_gt 1] at hz; exact hne_flux_gt hz
  have hpr_lt : prandtlFromTimes (1 / 2) 1 2 = 1 / 2 :=
    prandtlFromTimes_of_le_one (by norm_num) 1 2
  have hpr_gt : prandtlFromTimes 2 1 2 = 2 :=
    (prandtlFromTimes_of_one_lt (by norm_num) 1 2).trans (div_one 2)
  exact ⟨shear_c1, heul, one_pos, one_lt_two, hpr_lt, hpr_gt, htab_lt, hcons_lt, hm2_lt, hq_lt,
    hflx_lt, hfLt_ne, hgLt_ne, hne_s_lt, hne_qf_lt, hne_flux_lt, htab_gt, hcons_gt, hm2_gt, hq_gt,
    hflx_gt, hfGt_ne, hgGt_ne, hne_s_gt, hne_qf_gt, hne_flux_gt⟩

/-- Joint non-vacuity witness instantiating both `disc_table1_ce_order1_euler` and
`disc_table1_ce_nsf_fluxes` on `d2q25Nodes` under `.internalNonTranslational` for both
`Pr = 1 / 2 < 1` (`τ₁ = 1, τ₂ = 2`) and `Pr = 2 > 1` (`τ₁ = 1, τ₂ = 2`) with non-zero
perturbations and non-vanishing shear stress, Fourier heat flux, and NSF energy flux. -/
theorem disc_table1_ce_d2q25_internalNonTranslational_joint_witness :
    let v := d2q25Nodes
    let ρ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (2 + z.2.2 1)⁻¹
    let u : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z.2.2 1, 0]
    let T : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 + z.2.2 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    let pField : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ pressure (ρ z) 1 (T z)
    let f₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun z ↦ eqGradPop 4 v d2q25Weights (ρ z) (u z) 1 (T z) 1
    let g₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun z ↦ gEqGradPop .internalNonTranslational 2 v d2q25Weights (ρ z) (u z) 1 2 (T z) 1
    let Sf : Fin 25 → ℝ := fun i ↦ dt1 (fun z ↦ f₀ z i) 0 0 x₀ +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ f₀ z i) 0 0 x₀
    let Sg : Fin 25 → ℝ := fun i ↦ dt1 (fun z ↦ g₀ z i) 0 0 x₀ +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ g₀ z i) 0 0 x₀
    let fStarLt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun _ ↦ latticeGradPop23 4 v d2q25Weights 0 0
        (fun α ↦ -discM3Contracted v Sf α + 2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α)
    let gStarLt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun _ ↦ latticeGradPop23 2 v d2q25Weights (fun α ↦ -2 * discM1 v Sg α) 0 0
    let fLt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun z i ↦ -(dt1 (fun w ↦ f₀ w i) z.1 z.2.1 z.2.2 +
        ∑ α : Fin 2, v i α * dxCoord α (fun w ↦ f₀ w i) z.1 z.2.1 z.2.2) +
        (1 - 1 / 2 : ℝ) * fStarLt z i
    let gLt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun z i ↦ -(dt1 (fun w ↦ g₀ w i) z.1 z.2.1 z.2.2 +
        ∑ α : Fin 2, v i α * dxCoord α (fun w ↦ g₀ w i) z.1 z.2.1 z.2.2) +
        (1 - 1 / 2 : ℝ) * gStarLt z i
    let fStarGt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun _ ↦ latticeGradPop23 4 v d2q25Weights 0
        (fun α β ↦ -2 * discM2 v Sf α β)
        (fun α ↦ -2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α)
    let gStarGt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ := fun _ _ ↦ 0
    let fGt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun z i ↦ -(dt1 (fun w ↦ f₀ w i) z.1 z.2.1 z.2.2 +
        ∑ α : Fin 2, v i α * dxCoord α (fun w ↦ f₀ w i) z.1 z.2.1 z.2.2) +
        (1 - 1 / 2 : ℝ) * fStarGt z i
    let gGt : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ :=
      fun z i ↦ -(dt1 (fun w ↦ g₀ w i) z.1 z.2.1 z.2.2 +
        ∑ α : Fin 2, v i α * dxCoord α (fun w ↦ g₀ w i) z.1 z.2.1 z.2.2) +
        (1 - 1 / 2 : ℝ) * gStarGt z i
    IsCESpacetimeC1 ρ T u 0 0 x₀ ∧
    SatisfiesEulerOrder1 1 2 ρ T u 0 0 x₀ ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
    prandtlFromTimes (1 / 2) 1 2 = 1 / 2 ∧ prandtlFromTimes 2 1 2 = 2 ∧
    HasDiscTable1Moments .internalNonTranslational (1 / 2) v (u (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fLt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gLt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarLt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarLt (0, 0, x₀)) ∧
    HasDiscConservedMoments .internalNonTranslational (ρ (0, 0, x₀)) (u (0, 0, x₀))
      (totalEnergy (ρ (0, 0, x₀)) 2 (T (0, 0, x₀)) (u (0, 0, x₀))) v
      (f₀ (0, 0, x₀) + (1 : ℝ) • fLt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gLt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarLt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarLt (0, 0, x₀)) ∧
    (∀ α β : Fin 2, discM2 v (fLt (0, 0, x₀)) α β =
      nsStressTensor (1 / 2) 1 2 1 2 pField u 0 0 x₀ α β) ∧
    (∀ β : Fin 2, discHeatFlux .internalNonTranslational v (u (0, 0, x₀))
        (fLt (0, 0, x₀)) (gLt (0, 0, x₀)) β =
      fourierHeatFlux (1 / 2) 1 2 1 2 pField T 0 0 x₀ β) ∧
    (∀ β : Fin 2, discEnergyFlux .internalNonTranslational v (fLt (0, 0, x₀)) (gLt (0, 0, x₀)) β =
      nsfEnergyFlux (1 / 2) 1 2 1 2 pField T u 0 0 x₀ β) ∧
    fLt (0, 0, x₀) ≠ 0 ∧ gLt (0, 0, x₀) ≠ 0 ∧
    nsStressTensor (1 / 2) 1 2 1 2 pField u 0 0 x₀ 0 1 ≠ 0 ∧
    fourierHeatFlux (1 / 2) 1 2 1 2 pField T 0 0 x₀ 1 ≠ 0 ∧
    nsfEnergyFlux (1 / 2) 1 2 1 2 pField T u 0 0 x₀ 1 ≠ 0 ∧
    HasDiscTable1Moments .internalNonTranslational 2 v (u (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fGt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gGt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarGt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarGt (0, 0, x₀)) ∧
    HasDiscConservedMoments .internalNonTranslational (ρ (0, 0, x₀)) (u (0, 0, x₀))
      (totalEnergy (ρ (0, 0, x₀)) 2 (T (0, 0, x₀)) (u (0, 0, x₀))) v
      (f₀ (0, 0, x₀) + (1 : ℝ) • fGt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gGt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarGt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarGt (0, 0, x₀)) ∧
    (∀ α β : Fin 2, discTracelessM2 v (fGt (0, 0, x₀)) α β =
      nsStressTensor 2 1 2 1 2 pField u 0 0 x₀ α β -
        (if α = β then (1 : ℝ) else 0) / 2 *
          ∑ γ : Fin 2, nsStressTensor 2 1 2 1 2 pField u 0 0 x₀ γ γ) ∧
    discTraceM2 v (fGt (0, 0, x₀)) = 0 ∧
    (∀ β : Fin 2, discHeatFlux .internalNonTranslational v (u (0, 0, x₀))
        (fGt (0, 0, x₀)) (gGt (0, 0, x₀)) β =
      fourierHeatFlux 2 1 2 1 2 pField T 0 0 x₀ β) ∧
    (∀ β : Fin 2, discEnergyFlux .internalNonTranslational v (fGt (0, 0, x₀)) (gGt (0, 0, x₀)) β =
      nsfEnergyFlux 2 1 2 1 2 pField T u 0 0 x₀ β) ∧
    fGt (0, 0, x₀) ≠ 0 ∧ gGt (0, 0, x₀) ≠ 0 ∧
    nsStressTensor 2 1 2 1 2 pField u 0 0 x₀ 0 1 ≠ 0 ∧
    fourierHeatFlux 2 1 2 1 2 pField T 0 0 x₀ 1 ≠ 0 ∧
    nsfEnergyFlux 2 1 2 1 2 pField T u 0 0 x₀ 1 ≠ 0 := by
  intro v ρ u T x₀ pField f₀ g₀ Sf Sg fStarLt gStarLt fLt gLt fStarGt gStarGt fGt gGt
  have hf0_dep : ∀ z w, z.2.2 1 = w.2.2 1 → f₀ z = f₀ w := fun z w h ↦ by
    have hρ : ρ z = ρ w := congrArg (fun a ↦ (2 + a)⁻¹) h
    have hT : T z = T w := congrArg (fun a ↦ 2 + a) h
    have hu : u z = u w := by ext α; fin_cases α <;> simp [u, h]
    ext i; dsimp only [f₀]; rw [hρ, hT, hu]
  have hg0_dep : ∀ z w, z.2.2 1 = w.2.2 1 → g₀ z = g₀ w := fun z w h ↦ by
    have hρ : ρ z = ρ w := congrArg (fun a ↦ (2 + a)⁻¹) h
    have hT : T z = T w := congrArg (fun a ↦ 2 + a) h
    have hu : u z = u w := by ext α; fin_cases α <;> simp [u, h]
    ext i; dsimp only [g₀]; rw [hρ, hT, hu]
  have hf0_x : ∀ i : Fin 25, DifferentiableAt ℝ (fun y ↦ f₀ (0, 0, y) i) x₀ := fun i ↦ by
    simpa only [f₀, eqGradPop_apply, one_mul] using
      differentiableAt_gradHermiteExpansion_of_moments 1 d2q25Weights
        (fun y k idx ↦ eqMomentTensor 2 (ρ (0, 0, y)) (u (0, 0, y)) 1 (T (0, 0, y)) k idx)
        (fun k hk idx ↦ shear_eqMomentTensor_diff hk idx) v i
  have hg0_x : ∀ i : Fin 25, DifferentiableAt ℝ (fun y ↦ g₀ (0, 0, y) i) x₀ := fun i ↦ by
    simpa only [g₀, gEqGradPop_apply, one_mul] using
      differentiableAt_gradHermiteExpansion_of_moments 1 d2q25Weights
        (fun y k idx ↦ gEqMomentTensor .internalNonTranslational 2 (ρ (0, 0, y))
          (u (0, 0, y)) 1 2 (T (0, 0, y)) k idx)
        (fun k hk idx ↦ shear_gEqMomentTensor_diff .internalNonTranslational hk idx) v i
  have heqm_pos : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < 2 + y 1 →
      HasEquilibriumQuadMoments .internalNonTranslational v (ρ (0, 0, y)) (u (0, 0, y)) 1 2
        (T (0, 0, y)) (f₀ (0, 0, y)) (g₀ (0, 0, y)) := fun y hy ↦ by
    simpa only [d2q25ScaledNodes_one] using
      hasEquilibriumQuadMoments_d2q25_internalNonTranslational
        (ρ (0, 0, y)) (u (0, 0, y)) one_pos 2 hy one_pos
  obtain ⟨hf0_t1, hg0_t1, heqm_t1, heqm_x, hm0Sf, hm1Sf, hm2Sf, htrSf, henSf, _⟩ :=
    shear_streaming_moments .internalNonTranslational v f₀ g₀ hf0_dep hg0_dep hf0_x hg0_x heqm_pos
  have hm0Sf : discM0 Sf = 0 := hm0Sf
  have hm1Sf : discM1 v Sf = 0 := hm1Sf
  have hm2Sf : ∀ α β : Fin 2, discM2 v Sf α β = if α = β then 0 else 1 := hm2Sf
  have htrSf : discTraceM2 v Sf = 0 := htrSf
  have henSf : discEnergy .internalNonTranslational v Sf Sg = 0 := henSf
  have hm1Sg1 : discM1 v Sg 1 = 1 := splitII_d2q25_m1_sg_one g₀ (fun _ ↦ rfl) hg0_dep hg0_x
  have hen0 : discM0 Sg = 0 := by
    have h0 := henSf; rw [discEnergy_internalNonTranslational, htrSf, mul_zero, add_zero] at h0
    exact h0
  -- Pr = 1/2 < 1 (`τ₁ = 1, τ₂ = 2`)
  obtain ⟨hfSL0, hfSL1, hfSL2, hfSL34⟩ :=
    d2q25_latticeGradPop23_moments (N := 4) (by decide) le_rfl 0 (m2 := 0) (fun _ _ ↦ rfl)
      (fun α ↦ -discM3Contracted v Sf α + 2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α)
  obtain ⟨hfSL3c, hfSL4⟩ := hfSL34 rfl
  have hfSL0 : discM0 (fStarLt (0, 0, x₀)) = 0 := hfSL0
  have hfSL1 : ∀ α : Fin 2, discM1 v (fStarLt (0, 0, x₀)) α = 0 := hfSL1
  have hfSL2 : ∀ α β : Fin 2, discM2 v (fStarLt (0, 0, x₀)) α β = 0 := hfSL2
  have hfSL3c : ∀ α : Fin 2, discM3Contracted v (fStarLt (0, 0, x₀)) α =
      2 * (-discM3Contracted v Sf α + 2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α) :=
    hfSL3c
  have hfSL4 : ∀ α β γ δ : Fin 2, discM4 v (fStarLt (0, 0, x₀)) α β γ δ = 0 := hfSL4
  obtain ⟨hgSL0, hgSL1, hgSL2, -⟩ := d2q25_latticeGradPop23_moments (N := 2) le_rfl (by decide)
    (fun α ↦ -2 * discM1 v Sg α) (m2 := 0) (fun _ _ ↦ rfl) 0
  have hgSL0 : discM0 (gStarLt (0, 0, x₀)) = 0 := hgSL0
  have hgSL1 : ∀ α : Fin 2, discM1 v (gStarLt (0, 0, x₀)) α = -2 * discM1 v Sg α := hgSL1
  have hgSL2 : ∀ α β : Fin 2, discM2 v (gStarLt (0, 0, x₀)) α β = 0 := hgSL2
  have hfLt_eq : ∀ i, fLt (0, 0, x₀) i = -Sf i + (1 / 2 : ℝ) * fStarLt (0, 0, x₀) i :=
    fun i ↦ by dsimp only [fLt, Sf]; ring
  have hgLt_eq : ∀ i, gLt (0, 0, x₀) i = -Sg i + (1 / 2 : ℝ) * gStarLt (0, 0, x₀) i :=
    fun i ↦ by dsimp only [gLt, Sg]; ring
  have hm2fLt : ∀ α β, discM2 v (fLt (0, 0, x₀)) α β = -discM2 v Sf α β := fun α β ↦ by
    rw [discM2_def]; simp_rw [hfLt_eq, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_left_comm (v _ α * v _ β) (1 / 2 : ℝ), ← Finset.mul_sum,
      ← discM2_def, hfSL2 α β]; ring
  have hm1gLt : ∀ α, discM1 v (gLt (0, 0, x₀)) α = -2 * discM1 v Sg α := fun α ↦ by
    rw [discM1_apply]; simp_rw [hgLt_eq, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_left_comm (v _ α) (1 / 2 : ℝ), ← Finset.mul_sum,
      ← discM1_apply, hgSL1 α]; ring
  have htrfLt : discTraceM2 v (fLt (0, 0, x₀)) = 0 := by
    rw [discTraceM2_def, Fin.sum_univ_two, hm2fLt 0 0, hm2fLt 1 1]
    rw [discTraceM2_def, Fin.sum_univ_two] at htrSf; linarith
  have htab_lt : HasDiscTable1Moments .internalNonTranslational (1 / 2) v (u (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fLt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gLt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarLt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarLt (0, 0, x₀)) := by
    refine table1_of_zero_eq .internalNonTranslational (1 / 2) 1 v _ _ _ _ _ _ _ ?_
    rw [ite_eq_left_iff.mpr (by norm_num)]
    refine ⟨⟨hfSL0, by ext α; exact hfSL1 α, hfSL2, fun α ↦ ?_, hfSL4⟩,
      ⟨hgSL0, by ext α; rw [hgSL1 α, hm1gLt α], hgSL2⟩⟩
    rw [hfSL3c α, discM3Contracted_def (f := fLt (0, 0, x₀))]
    simp_rw [hfLt_eq, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      mul_left_comm (v _ α * ‖v _‖ ^ 2) (1 / 2 : ℝ), ← Finset.mul_sum,
      ← discM3Contracted_def, hfSL3c α]
    simp_rw [hm2fLt, mul_neg, Finset.sum_neg_distrib]; ring
  have hm0_lt : discM0 (fLt (0, 0, x₀)) = 0 := by
    simp_rw [discM0_def, hfLt_eq, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← discM0_def, hm0Sf, hfSL0]; ring
  have hm1_lt : discM1 v (fLt (0, 0, x₀)) = 0 := by
    ext α; have hα := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w α) hm1Sf
    simp only [PiLp.zero_apply] at hα ⊢
    simp_rw [discM1_apply, hfLt_eq, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_left_comm (v _ α) (1 / 2 : ℝ), ← Finset.mul_sum,
      ← discM1_apply, hα, hfSL1 α]; simp
  have he_lt : discEnergy .internalNonTranslational v (fLt (0, 0, x₀)) (gLt (0, 0, x₀)) = 0 := by
    rw [discEnergy_internalNonTranslational, htrfLt, mul_zero, add_zero, discM0_def]
    simp_rw [hgLt_eq, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← discM0_def, hen0, hgSL0]; ring
  obtain ⟨heul, hcons_lt, hm2_lt, hq_lt, hflx_lt, hfLt_ne, hne_s_lt, hne_qf_lt, hne_flux_lt⟩ :=
    shear_ce_branch .internalNonTranslational v f₀ g₀ fStarLt gStarLt fLt gLt (1 / 2) 1 2
      one_pos (by norm_num) (fun h ↦ by norm_num at h) hf0_t1 hf0_x hg0_t1 hg0_x heqm_t1
      heqm_x (fun i ↦ by dsimp only [fLt]; ring) (fun i ↦ by dsimp only [gLt]; ring)
      htab_lt hm0_lt hm1_lt he_lt
  have hgLt_ne : gLt (0, 0, x₀) ≠ 0 := fun h ↦ by
    have hz : discM1 v (gLt (0, 0, x₀)) 1 = 0 := by simp [discM1_apply, h]
    rw [hm1gLt 1, hm1Sg1] at hz; norm_num at hz
  -- Pr = 2 > 1 (`τ₁ = 1, τ₂ = 2`)
  obtain ⟨hfSG0, hfSG1, hfSG2, hfSG34⟩ :=
    d2q25_latticeGradPop23_moments (N := 4) (by decide) le_rfl 0
      (m2 := fun α β ↦ -2 * discM2 v Sf α β) (fun α β ↦ by rw [discM2_comm])
      (fun α ↦ -2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α)
  obtain ⟨hfSG3c, hfSG4⟩ := hfSG34 rfl
  have hfSG0 : discM0 (fStarGt (0, 0, x₀)) = 0 := hfSG0
  have hfSG1 : ∀ α : Fin 2, discM1 v (fStarGt (0, 0, x₀)) α = 0 := hfSG1
  have hfSG2 : ∀ α β : Fin 2,
      discM2 v (fStarGt (0, 0, x₀)) α β = -2 * discM2 v Sf α β := hfSG2
  have hfSG3c : ∀ α : Fin 2, discM3Contracted v (fStarGt (0, 0, x₀)) α =
      2 * (-2 * ∑ β : Fin 2, u (0, 0, x₀) β * discM2 v Sf β α) := hfSG3c
  have hfSG4 : ∀ α β γ δ : Fin 2, discM4 v (fStarGt (0, 0, x₀)) α β γ δ = 0 := hfSG4
  have hfGt_eq : ∀ i, fGt (0, 0, x₀) i = -Sf i + (1 / 2 : ℝ) * fStarGt (0, 0, x₀) i :=
    fun i ↦ by dsimp only [fGt, Sf]; ring
  have hgGt_eq : ∀ i, gGt (0, 0, x₀) i = -Sg i := fun i ↦ by dsimp only [gGt, gStarGt, Sg]; ring
  have hm2fGt : ∀ α β, discM2 v (fGt (0, 0, x₀)) α β = discM2 v (fStarGt (0, 0, x₀)) α β :=
    fun α β ↦ by
      rw [discM2_def]; simp_rw [hfGt_eq, mul_add, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, mul_left_comm (v _ α * v _ β) (1 / 2 : ℝ), ← Finset.mul_sum,
        ← discM2_def, hfSG2 α β]; ring
  have htrfGt : discTraceM2 v (fGt (0, 0, x₀)) = 0 := by
    rw [discTraceM2_def, Fin.sum_univ_two, hm2fGt 0 0, hm2fGt 1 1, hfSG2 0 0, hfSG2 1 1]
    rw [discTraceM2_def, Fin.sum_univ_two] at htrSf; linarith
  have htab_gt : HasDiscTable1Moments .internalNonTranslational 2 v (u (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fGt (0, 0, x₀)) (g₀ (0, 0, x₀) + (1 : ℝ) • gGt (0, 0, x₀))
      (f₀ (0, 0, x₀)) (g₀ (0, 0, x₀))
      (f₀ (0, 0, x₀) + (1 : ℝ) • fStarGt (0, 0, x₀))
      (g₀ (0, 0, x₀) + (1 : ℝ) • gStarGt (0, 0, x₀)) := by
    refine table1_of_zero_eq .internalNonTranslational 2 1 v _ _ _ _ _ _ _ ?_
    rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (by norm_num)]
    refine ⟨⟨hfSG0, by ext α; exact hfSG1 α, fun α β ↦ by rw [hm2fGt α β, htrfGt]; ring,
        fun α ↦ ?_, hfSG4⟩,
      ⟨by simp [gStarGt, discM0_def], by ext α; simp [gStarGt, discM1_apply],
        fun α β ↦ by simp [gStarGt, discM2_def]⟩⟩
    rw [hfSG3c α, htrfGt]; simp only [mul_zero, sub_zero]; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hm2fGt β α, hfSG2 β α]; ring
  have hm0_gt : discM0 (fGt (0, 0, x₀)) = 0 := by
    simp_rw [discM0_def, hfGt_eq, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← discM0_def, hm0Sf, hfSG0]; ring
  have hm1_gt : discM1 v (fGt (0, 0, x₀)) = 0 := by
    ext α; have hα := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w α) hm1Sf
    simp only [PiLp.zero_apply] at hα ⊢
    simp_rw [discM1_apply, hfGt_eq, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_left_comm (v _ α) (1 / 2 : ℝ), ← Finset.mul_sum,
      ← discM1_apply, hα, hfSG1 α]; norm_num
  have he_gt : discEnergy .internalNonTranslational v (fGt (0, 0, x₀)) (gGt (0, 0, x₀)) = 0 := by
    rw [discEnergy_internalNonTranslational, htrfGt, mul_zero, add_zero, discM0_def]
    simp_rw [hgGt_eq, Finset.sum_neg_distrib, ← discM0_def, hen0, neg_zero]
  obtain ⟨_, hcons_gt, hm2_gt, hq_gt, hflx_gt, hfGt_ne, hne_s_gt, hne_qf_gt, hne_flux_gt⟩ :=
    shear_ce_branch .internalNonTranslational v f₀ g₀ fStarGt gStarGt fGt gGt 2 1 2
      one_pos (by norm_num) (fun h ↦ by norm_num at h) hf0_t1 hf0_x hg0_t1 hg0_x heqm_t1
      heqm_x (fun i ↦ by dsimp only [fGt]; ring) (fun i ↦ by dsimp only [gGt]; ring)
      htab_gt hm0_gt hm1_gt he_gt
  have htl_gt : ∀ α β : Fin 2, discTracelessM2 v (fGt (0, 0, x₀)) α β =
      nsStressTensor 2 1 2 1 2 pField u 0 0 x₀ α β -
        (if α = β then (1 : ℝ) else 0) / 2 *
          ∑ γ : Fin 2, nsStressTensor 2 1 2 1 2 pField u 0 0 x₀ γ γ := fun α β ↦ by
    rw [discTracelessM2_def, hm2_gt α β, htrfGt, shear_nsStress_trace_zero]; ring
  have hgGt_ne : gGt (0, 0, x₀) ≠ 0 := fun h ↦ by
    have hz : discM1 v (gGt (0, 0, x₀)) 1 = 0 := by simp [discM1_apply, h]
    have hm1g : discM1 v (gGt (0, 0, x₀)) 1 = -1 := by
      rw [discM1_apply]
      simp_rw [hgGt_eq, mul_neg, Finset.sum_neg_distrib, ← discM1_apply, hm1Sg1]
    rw [hm1g] at hz; norm_num at hz
  have hpr_lt : prandtlFromTimes (1 / 2) 1 2 = 1 / 2 :=
    prandtlFromTimes_of_le_one (by norm_num) 1 2
  have hpr_gt : prandtlFromTimes 2 1 2 = 2 :=
    (prandtlFromTimes_of_one_lt (by norm_num) 1 2).trans (div_one 2)
  exact ⟨shear_c1, heul, one_pos, one_lt_two, hpr_lt, hpr_gt, htab_lt, hcons_lt, hm2_lt, hq_lt,
    hflx_lt, hfLt_ne, hgLt_ne, hne_s_lt, hne_qf_lt, hne_flux_lt, htab_gt, hcons_gt, htl_gt, htrfGt,
    hq_gt, hflx_gt, hfGt_ne, hgGt_ne, hne_s_gt, hne_qf_gt, hne_flux_gt⟩

end Papers.arxiv_2510_04197
