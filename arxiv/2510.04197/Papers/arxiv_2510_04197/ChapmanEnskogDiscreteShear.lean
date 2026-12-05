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
public import Papers.arxiv_2510_04197.ChapmanEnskogDiscrete
public import Papers.arxiv_2510_04197.ChapmanEnskogDiscreteProducers
public import Papers.arxiv_2510_04197.ChapmanEnskogEuler
public import Papers.arxiv_2510_04197.ChapmanEnskogTransport
public import Papers.arxiv_2510_04197.DiscreteQuasiEq
public import Papers.arxiv_2510_04197.GradHermite
public import Papers.arxiv_2510_04197.GradHermiteEquilibria
public import Papers.arxiv_2510_04197.Model
public import Papers.arxiv_2510_04197.QuadratureLattices

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady 2D Shear Flow and Discrete Chapman--Enskog Branch Helpers

Reusable steady 2D compressible shear/thermal flow fields (`shearRho`, `shearU`, `shearT`,
`shearX0`), equilibrium-moment differentiability and streaming-moment computations, Table-1
perturbation moment reduction (`table1_of_zero_eq`), and the discrete Chapman--Enskog branch
lemma (`shear_ce_branch`) supporting the D2Q16 and D2Q25 joint non-vacuity witnesses
(`arXiv:2510.04197v2`, Section 2.3.3--2.3.4 `_main.tex:791-1056`, Appendix B
`_main.tex:1889-2365`, Appendix E `_main.tex:2655-2716`).
-/

public section
noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Steady 2D compressible shear/thermal flow and streaming-moment helpers -/

private def shearProj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma shear_dxCoord_comp1 {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ} {g' : ℝ}
    (hF : ∀ y, F (t₁, t₂, y) = G (y 1)) (hG : HasDerivAt G g' (x 1)) (α : Fin 2) :
    dxCoord α F t₁ t₂ x = if α = 1 then g' else 0 := by
  rw [dxCoord_apply, show (fun y ↦ F (t₁, t₂, y)) = G ∘ ⇑shearProj1 from funext hF,
    (hG.comp_hasFDerivAt x shearProj1.hasFDerivAt).fderiv]
  fin_cases α <;> simp [shearProj1, PiLp.proj_apply]

private lemma shear_dxCoord0_const {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hF : DifferentiableAt ℝ (fun y ↦ F (t₁, t₂, y)) x)
    (hdep : ∀ y, y 1 = x 1 → F (t₁, t₂, y) = F (t₁, t₂, x)) :
    dxCoord 0 F t₁ t₂ x = 0 := by
  have hd0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single 0 (1 : ℝ))).const_add x
  have hfx : HasFDerivAt (fun y ↦ F (t₁, t₂, y))
      (fderiv ℝ (fun y ↦ F (t₁, t₂, y)) x) (x + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by
    simpa using hF.hasFDerivAt
  have hcomp := (hfx.comp_hasDerivAt 0 hd0).deriv
  have hc : (fun s : ℝ ↦ F (t₁, t₂, x + s • EuclideanSpace.single 0 (1 : ℝ))) =
      fun _ ↦ F (t₁, t₂, x) :=
    funext fun s ↦ hdep _ (by simp)
  rw [dxCoord_apply, ← hcomp]; dsimp only [Function.comp_def]; rw [hc, deriv_const]

private lemma shear_dxCoord1_const_on_pos {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < 2 + x 1) (c : ℝ)
    (hF : ∀ y, 0 < 2 + y 1 → F (0, 0, y) = c) :
    dxCoord 1 F 0 0 x = 0 := by
  have hnh : ∀ᶠ y in 𝓝 x, 0 < 2 + y 1 :=
    (isOpen_lt continuous_const (continuous_const.add shearProj1.continuous)).mem_nhds hx
  have heq : (fun y ↦ F (0, 0, y)) =ᶠ[𝓝 x] fun _ ↦ c := hnh.mono fun y hy ↦ hF y hy
  rw [dxCoord_apply, heq.fderiv_eq, fderiv_const_apply, zero_apply]

/-- Differentiability of an order-`N` discrete Grad--Hermite expansion when each prescribed
moment tensor component up to order `N` is differentiable at `x`. -/
theorem differentiableAt_gradHermiteExpansion_of_moments {d N Q : ℕ}
    (θref : ℝ) (w : Fin Q → ℝ)
    (M : EuclideanSpace ℝ (Fin 2) → (k : ℕ) → (Fin k → Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hM : ∀ k ≤ N, ∀ idx : Fin k → Fin d, DifferentiableAt ℝ (fun y ↦ M y k idx) x)
    (vQ : Fin Q → EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    DifferentiableAt ℝ (fun y ↦ gradHermiteExpansion N
      (fun n idx ↦ hermiteCoeffFromMoments (M y) n idx θref) θref (w i) (vQ i)) x := by
  simp only [gradHermiteExpansion_apply, gradHermiteTerm_apply]
  refine (DifferentiableAt.fun_sum fun n hn ↦ ?_).const_mul (w i)
  have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  refine (DifferentiableAt.fun_sum fun idx _ ↦ ?_).const_mul _
  refine DifferentiableAt.mul_const ?_ _
  simp only [hermiteCoeffFromMoments_def, momentEval_def]
  refine DifferentiableAt.fun_sum fun e he ↦ ?_
  have hdeg : ∑ c : Fin d, e c ≤ n := by
    have hle := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ (fun _ (r : ℕ) ↦ r) (fun _ ↦ rfl)] at hle
    exact hle.trans (hermitePolyTensor_totalDegree_le n idx θref)
  exact (hM _ (hdeg.trans hn_le) (canonTuple e)).const_mul _

/-- Steady 2D shear density field `ρ(z) = (2 + x₁)⁻¹`. -/
abbrev shearRho : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (2 + z.2.2 1)⁻¹

/-- Steady 2D shear velocity field `u(z) = (x₁, 0)`. -/
abbrev shearU : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun z ↦ WithLp.toLp 2 ![z.2.2 1, 0]

/-- Steady 2D shear temperature field `T(z) = 2 + x₁`. -/
abbrev shearT : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 + z.2.2 1

/-- Base evaluation point `(0, 1 / 2)` for the steady 2D shear/thermal flow. -/
abbrev shearX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]

/-- Second coordinate of the base point `shearX0`. -/
theorem shearX0_coord1 : shearX0 1 = 1 / 2 := by rfl

private lemma shearX0_pos : (0 : ℝ) < 2 + shearX0 1 := by rw [shearX0_coord1]; norm_num

/-- Coordinate representation of `shearU`. -/
theorem shearU_coord (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    shearU z α = if α = 0 then z.2.2 1 else 0 := by fin_cases α <;> rfl

private lemma shear_pos_nhds : ∀ᶠ y in 𝓝 shearX0, 0 < 2 + y 1 :=
  (isOpen_lt continuous_const (continuous_const.add shearProj1.continuous)).mem_nhds shearX0_pos

/-- Spacetime `C¹` and positivity witness for `(shearRho, shearT, shearU)` at `(0, 0, shearX0)`. -/
theorem shear_c1 : IsCESpacetimeC1 shearRho shearT shearU 0 0 shearX0 := by
  rw [isCESpacetimeC1_iff]
  have hux : DifferentiableAt ℝ (fun y ↦ shearU (0, 0, y)) shearX0 := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      shearProj1.smulRight (EuclideanSpace.single 0 (1 : ℝ))
    rw [show (fun y ↦ shearU (0, 0, y)) = L from funext fun y ↦ by
      ext α; fin_cases α <;> simp [L, shearProj1]]
    exact L.differentiableAt
  exact ⟨by positivity [shearX0_pos], shearX0_pos,
    differentiableAt_const (shearRho (0, 0, shearX0)),
    ((differentiableAt_const (2 : ℝ)).fun_add shearProj1.differentiableAt).inv shearX0_pos.ne',
    differentiableAt_const (shearT (0, 0, shearX0)),
    (differentiableAt_const (2 : ℝ)).fun_add shearProj1.differentiableAt,
    differentiableAt_const (shearU (0, 0, shearX0)), hux⟩

private lemma shear_p_val {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1) (t₁ t₂ : ℝ) :
    pressure (shearRho (t₁, t₂, y)) 1 (shearT (t₁, t₂, y)) = 1 := by
  rw [pressure_def]; field_simp [hy.ne']

private lemma shear_totalEnergy_val {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < 2 + y 1) :
    (totalEnergy (shearRho (0, 0, y)) 2 (shearT (0, 0, y)) (shearU (0, 0, y)) + 1) *
      shearT (0, 0, y) = 6 + 3 * y 1 + (1 / 2 : ℝ) * y 1 ^ 2 := by
  rw [totalEnergy_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, shearU_coord,
    shearU_coord]
  simp; field_simp [hy.ne']; ring

/-- Differentiability at `shearX0` of `eqMomentTensor` up to order `4` on the shear flow. -/
theorem shear_eqMomentTensor_diff {m : ℕ} (hm : m ≤ 4) (idx : Fin m → Fin 2) :
    DifferentiableAt ℝ (fun y ↦ eqMomentTensor 2
      (shearRho (0, 0, y)) (shearU (0, 0, y)) 1 (shearT (0, 0, y)) m idx) shearX0 := by
  have hρ := shear_c1.diff_x_rho; have hT := shear_c1.diff_x_T; have hu := shear_c1.diff_x_uCoord
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl
  · exact hρ.congr_of_eventuallyEq
      (shear_pos_nhds.mono fun y hy ↦ eqMomentTensor_zero 2 _ _ one_pos hy idx)
  · rw [show idx = ![idx 0] from funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl]
    exact (hρ.fun_mul (hu (idx 0))).congr_of_eventuallyEq
      (shear_pos_nhds.mono fun y hy ↦ eqMomentTensor_one 2 _ _ one_pos hy (idx 0))
  · rw [show idx = ![idx 0, idx 1] from funext fun j ↦ by fin_cases j <;> rfl]
    exact (((hρ.fun_mul (hu (idx 0))).fun_mul (hu (idx 1))).fun_add
        (differentiableAt_const (if idx 0 = idx 1 then (1 : ℝ) else 0))).congr_of_eventuallyEq
      (shear_pos_nhds.mono fun y hy ↦ (eqMomentTensor_two 2 _ _ one_pos hy _ _).trans (by
        have hp : shearRho (0, 0, y) * 1 * shearT (0, 0, y) = 1 := by field_simp [hy.ne']
        rw [hp, one_mul]))
  · rw [show idx = ![idx 0, idx 1, idx 2] from funext fun j ↦ by fin_cases j <;> rfl]
    have hcyc : DifferentiableAt ℝ (fun y ↦ cyc3 (shearU (0, 0, y)) (idx 0) (idx 1) (idx 2))
        shearX0 := by
      simp_rw [cyc3_apply]
      exact (((hu (idx 0)).mul_const _).fun_add ((hu (idx 1)).mul_const _)).fun_add
        ((hu (idx 2)).mul_const _)
    exact ((((hρ.fun_mul (hu (idx 0))).fun_mul (hu (idx 1))).fun_mul (hu (idx 2))).fun_add
        hcyc).congr_of_eventuallyEq
      (shear_pos_nhds.mono fun y hy ↦ (eqMomentTensor_three 2 _ _ one_pos hy _ _ _).trans (by
        have hp : shearRho (0, 0, y) * 1 * shearT (0, 0, y) = 1 := by field_simp [hy.ne']
        rw [hp, one_mul]))
  · rw [show idx = ![idx 0, idx 1, idx 2, idx 3] from funext fun j ↦ by fin_cases j <;> rfl]
    have hcyc6 : DifferentiableAt ℝ
        (fun y ↦ cyc6 (shearU (0, 0, y)) (idx 0) (idx 1) (idx 2) (idx 3)) shearX0 := by
      simp_rw [cyc6_apply]
      exact (((((((hu (idx 0)).fun_mul (hu (idx 1))).mul_const _).fun_add
        (((hu (idx 0)).fun_mul (hu (idx 2))).mul_const _)).fun_add
        (((hu (idx 0)).fun_mul (hu (idx 3))).mul_const _)).fun_add
        (((hu (idx 1)).fun_mul (hu (idx 2))).mul_const _)).fun_add
        (((hu (idx 1)).fun_mul (hu (idx 3))).mul_const _)).fun_add
        (((hu (idx 2)).fun_mul (hu (idx 3))).mul_const _)
    exact ((((((hρ.fun_mul (hu (idx 0))).fun_mul (hu (idx 1))).fun_mul
        (hu (idx 2))).fun_mul (hu (idx 3))).fun_add hcyc6).fun_add
      ((hT.const_mul 1).mul_const _)).congr_of_eventuallyEq
      (shear_pos_nhds.mono fun y hy ↦ (eqMomentTensor_four 2 _ _ one_pos hy _ _ _ _).trans (by
        have hp : shearRho (0, 0, y) * 1 * shearT (0, 0, y) = 1 := by field_simp [hy.ne']
        have hp2 : shearRho (0, 0, y) * (1 * shearT (0, 0, y)) ^ 2 = 1 * shearT (0, 0, y) := by
          field_simp [hy.ne']
        rw [hp, one_mul, hp2]))

/-- Differentiability at `shearX0` of `gEqMomentTensor` up to order `2` on the shear flow. -/
theorem shear_gEqMomentTensor_diff (split : EnergySplit) {m : ℕ} (hm : m ≤ 2)
    (idx : Fin m → Fin 2) :
    DifferentiableAt ℝ (fun y ↦ gEqMomentTensor split 2
      (shearRho (0, 0, y)) (shearU (0, 0, y)) 1 2 (shearT (0, 0, y)) m idx) shearX0 := by
  have hT := shear_c1.diff_x_T; have hu := shear_c1.diff_x_uCoord
  have hE := shear_c1.diff_x_totalEnergy 2
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  cases split
  · rcases hm_cases with rfl | rfl | rfl
    · exact hE.congr_of_eventuallyEq
        (shear_pos_nhds.mono fun y hy ↦ gEqMomentTensor_totalEnergy_zero 2 _ _ one_pos 2 hy idx)
    · rw [show idx = ![idx 0] from funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl]
      exact ((hu (idx 0)).fun_mul
          (hE.fun_add (differentiableAt_const (1 : ℝ)))).congr_of_eventuallyEq
        (shear_pos_nhds.mono fun y hy ↦
          (gEqMomentTensor_totalEnergy_one 2 _ _ one_pos 2 hy _).trans (by
            have hp : shearRho (0, 0, y) * 1 * shearT (0, 0, y) = 1 := by field_simp [hy.ne']
            rw [hp]))
    · rw [show idx = ![idx 0, idx 1] from funext fun j ↦ by fin_cases j <;> rfl]
      exact ((((hu (idx 0)).fun_mul (hu (idx 1))).fun_add
        ((hE.fun_add (differentiableAt_const (1 : ℝ))).fun_mul
          (((hu (idx 0)).fun_mul (hu (idx 1))).fun_add
            ((hT.const_mul 1).mul_const _))))).congr_of_eventuallyEq
        (shear_pos_nhds.mono fun y hy ↦
          (gEqMomentTensor_totalEnergy_two 2 _ _ one_pos 2 hy _ _).trans (by
            have hp : shearRho (0, 0, y) * 1 * shearT (0, 0, y) = 1 := by field_simp [hy.ne']
            rw [hp, one_mul]))
  · rcases hm_cases with rfl | rfl | rfl
    · exact (differentiableAt_const 1).congr_of_eventuallyEq (shear_pos_nhds.mono fun y hy ↦
        (gEqMomentTensor_internalNonTranslational_zero 2 _ _ one_pos 2 hy idx).trans (by
          norm_num; field_simp [hy.ne']; ring))
    · rw [show idx = ![idx 0] from funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl]
      exact (hu (idx 0)).congr_of_eventuallyEq (shear_pos_nhds.mono fun y hy ↦
        (gEqMomentTensor_internalNonTranslational_one 2 _ _ one_pos 2 hy _).trans (by
          norm_num; field_simp [hy.ne']; ring))
    · rw [show idx = ![idx 0, idx 1] from funext fun j ↦ by fin_cases j <;> rfl]
      exact (((hu (idx 0)).fun_mul (hu (idx 1))).fun_add
        ((hT.const_mul 1).mul_const (if idx 0 = idx 1 then (1 : ℝ) else 0))).congr_of_eventuallyEq
        (shear_pos_nhds.mono fun y hy ↦
          (gEqMomentTensor_internalNonTranslational_two 2 _ _ one_pos 2 hy _ _).trans (by
            norm_num; field_simp [hy.ne']; ring))

private lemma shear_dx_u (α β : Fin 2) :
    dxCoord α (fun z ↦ shearU z β) 0 0 shearX0 = if α = 1 ∧ β = 0 then 1 else 0 := by
  fin_cases β
  · simpa using shear_dxCoord_comp1 (F := fun z ↦ shearU z 0) (t₁ := 0) (t₂ := 0) (x := shearX0)
      (G := fun s ↦ s) (fun _ ↦ rfl) (hasDerivAt_id (shearX0 1)) α
  · rw [dxCoord_congr α (G := fun _ ↦ (0 : ℝ)) fun _ ↦ rfl, dxCoord_const]
    fin_cases α <;> simp

private lemma shear_divVec_zero : divVec (fun z γ ↦ shearU z γ) 0 0 shearX0 = 0 := by
  rw [divVec_apply, Fin.sum_univ_two, shear_dx_u, shear_dx_u]; simp

/-- Trace-free Navier--Stokes viscous stress tensor for the shear flow at `(0, 0, shearX0)`. -/
theorem shear_nsStress_trace_zero (Pr τ₁ τ₂ : ℝ) :
    ∑ γ : Fin 2, nsStressTensor Pr τ₁ τ₂ 1 2 (fun z ↦ pressure (shearRho z) 1 (shearT z))
      shearU 0 0 shearX0 γ γ = 0 := by
  rw [Fin.sum_univ_two, nsStressTensor_apply, nsStressTensor_apply, shearViscosity_apply,
    shear_divVec_zero, shear_dx_u 0 0, shear_dx_u 1 1]
  norm_num

private lemma shear_flux_values (Pr τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    let pField : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ pressure (shearRho z) 1 (shearT z)
    nsStressTensor Pr τ₁ τ₂ 1 2 pField shearU 0 0 shearX0 0 1 = -tauMom Pr τ₁ τ₂ ∧
    nsStressTensor Pr τ₁ τ₂ 1 2 pField shearU 0 0 shearX0 0 1 ≠ 0 ∧
    fourierHeatFlux Pr τ₁ τ₂ 1 2 pField shearT 0 0 shearX0 1 = -3 * tauTh Pr τ₁ τ₂ ∧
    fourierHeatFlux Pr τ₁ τ₂ 1 2 pField shearT 0 0 shearX0 1 ≠ 0 ∧
    nsfEnergyFlux Pr τ₁ τ₂ 1 2 pField shearT shearU 0 0 shearX0 1 =
      -3 * tauTh Pr τ₁ τ₂ - tauMom Pr τ₁ τ₂ / 2 ∧
    nsfEnergyFlux Pr τ₁ τ₂ 1 2 pField shearT shearU 0 0 shearX0 1 ≠ 0 := by
  intro pField
  have hmom : 0 < tauMom Pr τ₁ τ₂ := by rw [tauMom_def]; split_ifs <;> assumption
  have hth : 0 < tauTh Pr τ₁ τ₂ := by rw [tauTh_def]; split_ifs <;> assumption
  have hs01 : nsStressTensor Pr τ₁ τ₂ 1 2 pField shearU 0 0 shearX0 0 1 = -tauMom Pr τ₁ τ₂ := by
    rw [nsStressTensor_apply, shearViscosity_apply]
    dsimp only [pField]
    rw [shear_p_val shearX0_pos 0 0, shear_divVec_zero, shear_dx_u 0 1, shear_dx_u 1 0]
    norm_num
  have hs11 : nsStressTensor Pr τ₁ τ₂ 1 2 pField shearU 0 0 shearX0 1 1 = 0 := by
    rw [nsStressTensor_apply, shearViscosity_apply]
    dsimp only [pField]
    rw [shear_p_val shearX0_pos 0 0, shear_divVec_zero, shear_dx_u 1 1]
    norm_num
  have hdx_T : dxCoord 1 shearT 0 0 shearX0 = 1 := by
    simpa using shear_dxCoord_comp1 (F := shearT) (t₁ := 0) (t₂ := 0) (x := shearX0)
      (G := fun s ↦ 2 + s) (fun _ ↦ rfl)
      ((hasDerivAt_const (shearX0 1) 2).add (hasDerivAt_id (shearX0 1))) 1
  have hqf1 : fourierHeatFlux Pr τ₁ τ₂ 1 2 pField shearT 0 0 shearX0 1 = -3 * tauTh Pr τ₁ τ₂ := by
    rw [fourierHeatFlux_apply, thermalConductivity_apply]
    dsimp only [pField]
    rw [shear_p_val shearX0_pos 0 0, heatCapacityP_def, hdx_T]
    ring
  have hqh1 : viscousHeatingVec Pr τ₁ τ₂ 1 2 pField shearU 0 0 shearX0 1 =
      -(1 / 2 : ℝ) * tauMom Pr τ₁ τ₂ := by
    rw [viscousHeatingVec_apply, Fin.sum_univ_two, hs01, hs11, shearU_coord, shearU_coord,
      shearX0_coord1]
    simp
  have hne_flux : nsfEnergyFlux Pr τ₁ τ₂ 1 2 pField shearT shearU 0 0 shearX0 1 =
      -3 * tauTh Pr τ₁ τ₂ - tauMom Pr τ₁ τ₂ / 2 := by
    rw [nsfEnergyFlux_apply, hqf1, hqh1]; ring
  exact ⟨hs01, by rw [hs01]; linarith, hqf1, by rw [hqf1]; linarith, hne_flux,
    by rw [hne_flux]; linarith⟩

private lemma dxCoord1_sum_mul {Q : ℕ} (c : Fin Q → ℝ)
    {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin Q → ℝ}
    (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F (0, 0, y) i) shearX0) :
    (∑ i : Fin Q, c i * dxCoord 1 (fun z ↦ F z i) 0 0 shearX0) =
      dxCoord 1 (fun z ↦ ∑ i : Fin Q, c i * F z i) 0 0 shearX0 := by
  have hsum : (∑ i : Fin Q, c i * dxCoord 1 (fun z ↦ F z i) 0 0 shearX0) =
      ∑ i : Fin Q, dxCoord 1 (fun z ↦ c i * F z i) 0 0 shearX0 :=
    Finset.sum_congr rfl fun i _ ↦ (dxCoord_const_mul 1 (c i) (hF i)).symm
  rw [hsum, ← dxCoord_sum 1 Finset.univ (H := fun i z ↦ c i * F z i) fun i _ ↦
    (hF i).const_mul (c i)]

/-- Streaming-operator (`∂_t + v · ∇`) moments at `(0, 0, shearX0)` for any discrete
equilibrium populations `(f₀, g₀)` depending only on `x₁` and matching
`HasEquilibriumQuadMoments` on `{y | 0 < 2 + y 1}`. -/
theorem shear_streaming_moments (split : EnergySplit) {Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin 2))
    (f₀ g₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin Q → ℝ)
    (hf0_dep : ∀ z w, z.2.2 1 = w.2.2 1 → f₀ z = f₀ w)
    (hg0_dep : ∀ z w, z.2.2 1 = w.2.2 1 → g₀ z = g₀ w)
    (hf0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ f₀ (0, 0, y) i) shearX0)
    (hg0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ g₀ (0, 0, y) i) shearX0)
    (heqm_pos : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < 2 + y 1 →
      HasEquilibriumQuadMoments split v (shearRho (0, 0, y)) (shearU (0, 0, y)) 1 2
        (shearT (0, 0, y)) (f₀ (0, 0, y)) (g₀ (0, 0, y))) :
    let Sf : Fin Q → ℝ := fun i ↦ dt1 (fun z ↦ f₀ z i) 0 0 shearX0 +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ f₀ z i) 0 0 shearX0
    let Sg : Fin Q → ℝ := fun i ↦ dt1 (fun z ↦ g₀ z i) 0 0 shearX0 +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ g₀ z i) 0 0 shearX0
    (∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ f₀ (s, 0, shearX0) i) 0) ∧
    (∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ g₀ (s, 0, shearX0) i) 0) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), HasEquilibriumQuadMoments split v (shearRho (s, 0, shearX0))
      (shearU (s, 0, shearX0)) 1 2 (shearT (s, 0, shearX0))
      (f₀ (s, 0, shearX0)) (g₀ (s, 0, shearX0))) ∧
    (∀ᶠ y in 𝓝 shearX0, HasEquilibriumQuadMoments split v (shearRho (0, 0, y))
      (shearU (0, 0, y)) 1 2 (shearT (0, 0, y)) (f₀ (0, 0, y)) (g₀ (0, 0, y))) ∧
    discM0 Sf = 0 ∧ discM1 v Sf = 0 ∧
    (∀ α β : Fin 2, discM2 v Sf α β = if α = β then 0 else 1) ∧
    discTraceM2 v Sf = 0 ∧ discEnergy split v Sf Sg = 0 ∧
    (∀ β : Fin 2, discEnergyFlux split v Sf Sg β = if β = 1 then 7 / 2 else 0) := by
  intro Sf Sg
  have hf0_t1 : ∀ i, DifferentiableAt ℝ (fun s ↦ f₀ (s, 0, shearX0) i) 0 := fun i ↦ by
    rw [show (fun s ↦ f₀ (s, 0, shearX0) i) = fun _ ↦ f₀ (0, 0, shearX0) i from
      funext fun s ↦ congrFun (hf0_dep (s, 0, shearX0) (0, 0, shearX0) rfl) i]
    exact differentiableAt_const _
  have hg0_t1 : ∀ i, DifferentiableAt ℝ (fun s ↦ g₀ (s, 0, shearX0) i) 0 := fun i ↦ by
    rw [show (fun s ↦ g₀ (s, 0, shearX0) i) = fun _ ↦ g₀ (0, 0, shearX0) i from
      funext fun s ↦ congrFun (hg0_dep (s, 0, shearX0) (0, 0, shearX0) rfl) i]
    exact differentiableAt_const _
  have heqm_t1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasEquilibriumQuadMoments split v (shearRho (s, 0, shearX0))
      (shearU (s, 0, shearX0)) 1 2 (shearT (s, 0, shearX0))
      (f₀ (s, 0, shearX0)) (g₀ (s, 0, shearX0)) :=
    Filter.Eventually.of_forall fun s ↦ by
      rw [hf0_dep (s, 0, shearX0) (0, 0, shearX0) rfl,
        hg0_dep (s, 0, shearX0) (0, 0, shearX0) rfl]
      exact heqm_pos shearX0 shearX0_pos
  have heqm_x : ∀ᶠ y in 𝓝 shearX0, HasEquilibriumQuadMoments split v (shearRho (0, 0, y))
      (shearU (0, 0, y)) 1 2 (shearT (0, 0, y)) (f₀ (0, 0, y)) (g₀ (0, 0, y)) :=
    shear_pos_nhds.mono fun y hy ↦ heqm_pos y hy
  have hSf_eq : ∀ i, Sf i = v i 1 * dxCoord 1 (fun z ↦ f₀ z i) 0 0 shearX0 := fun i ↦ by
    dsimp only [Sf]
    rw [dt1_congr (G := fun _ ↦ f₀ (0, 0, shearX0) i) fun s ↦
        congrFun (hf0_dep (s, 0, shearX0) (0, 0, shearX0) rfl) i, dt1_const, zero_add,
      Fin.sum_univ_two, shear_dxCoord0_const (hf0_x i) fun y hy ↦
        congrFun (hf0_dep (0, 0, y) (0, 0, shearX0) hy) i, mul_zero, zero_add]
  have hSg_eq : ∀ i, Sg i = v i 1 * dxCoord 1 (fun z ↦ g₀ z i) 0 0 shearX0 := fun i ↦ by
    dsimp only [Sg]
    rw [dt1_congr (G := fun _ ↦ g₀ (0, 0, shearX0) i) fun s ↦
        congrFun (hg0_dep (s, 0, shearX0) (0, 0, shearX0) rfl) i, dt1_const, zero_add,
      Fin.sum_univ_two, shear_dxCoord0_const (hg0_x i) fun y hy ↦
        congrFun (hg0_dep (0, 0, y) (0, 0, shearX0) hy) i, mul_zero, zero_add]
  have hm0 : discM0 Sf = 0 := by
    rw [discM0_def]; simp_rw [hSf_eq, dxCoord1_sum_mul _ hf0_x]
    exact shear_dxCoord1_const_on_pos shearX0_pos 0 fun y hy ↦ by
      have hm := ((hasEquilibriumQuadMoments_iff split v _ _ 1 2 _ _ _).mp
        (heqm_pos y hy)).2.1 1
      rw [discM1_apply] at hm; simpa [shearU_coord] using hm
  have hm1 : discM1 v Sf = 0 := by
    ext β; rw [PiLp.zero_apply, discM1_apply]; simp_rw [hSf_eq, ← mul_assoc,
      dxCoord1_sum_mul _ hf0_x]
    exact shear_dxCoord1_const_on_pos shearX0_pos (if β = 1 then 1 else 0) fun y hy ↦ by
      have hm := ((hasEquilibriumQuadMoments_iff split v _ _ 1 2 _ _ _).mp
        (heqm_pos y hy)).2.2.1 β 1
      rw [discM2_def] at hm; rw [hm, shearU_coord, shear_p_val hy]; simp
  have hm2 : ∀ α β : Fin 2, discM2 v Sf α β = if α = β then 0 else 1 := fun α β ↦ by
    rw [discM2_def]; simp_rw [hSf_eq, ← mul_assoc, dxCoord1_sum_mul _ hf0_x]
    rw [dxCoord_congr 1 (G := fun z ↦ discM3 v (f₀ z) α β 1) fun y ↦ by rw [discM3_def]]
    have hform : (fun y ↦ discM3 v (f₀ (0, 0, y)) α β 1) =ᶠ[𝓝 shearX0]
        fun y ↦ (if α = β then (0 : ℝ) else 1) * y 1 :=
      shear_pos_nhds.mono fun y hy ↦ by
        have hm := ((hasEquilibriumQuadMoments_iff split v _ _ 1 2 _ _ _).mp
          (heqm_pos y hy)).2.2.2.1 α β 1
        dsimp only
        rw [hm, shear_p_val hy, cyc3_apply, shearU_coord, shearU_coord, shearU_coord]
        fin_cases α <;> fin_cases β <;> simp
    rw [dxCoord_congr_nhds 1 (F := fun z ↦ discM3 v (f₀ z) α β 1)
      (G := fun z ↦ (if α = β then (0 : ℝ) else 1) * z.2.2 1) hform]
    simpa using shear_dxCoord_comp1 (F := fun z ↦ (if α = β then (0 : ℝ) else 1) * z.2.2 1)
      (t₁ := 0) (t₂ := 0) (x := shearX0)
      (G := fun s ↦ (if α = β then (0 : ℝ) else 1) * s) (fun _ ↦ rfl)
      ((hasDerivAt_id (shearX0 1)).const_mul _ |>.congr_deriv (mul_one _)) 1
  have htr : discTraceM2 v Sf = 0 := by
    rw [discTraceM2_def, Fin.sum_univ_two, hm2 0 0, hm2 1 1]; simp
  have hen : discEnergy split v Sf Sg = 0 := by
    have hesum : discEnergy split v Sf Sg =
        dxCoord 1 (fun z ↦ discEnergyFlux split v (f₀ z) (g₀ z) 1) 0 0 shearX0 := by
      cases split
      · rw [discEnergy_totalEnergy, discM0_def]; simp_rw [hSg_eq, dxCoord1_sum_mul _ hg0_x]
        exact dxCoord_congr 1 fun y ↦ by rw [discEnergyFlux_totalEnergy_apply, discM1_apply]
      · rw [discEnergy_internalNonTranslational_eq_sum]
        have hsum : ∑ i : Fin Q, (Sg i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * Sf i) =
            (∑ i : Fin Q, v i 1 * dxCoord 1 (fun z ↦ g₀ z i) 0 0 shearX0) +
            ∑ i : Fin Q,
              ((1 / 2 : ℝ) * ‖v i‖ ^ 2 * v i 1) * dxCoord 1 (fun z ↦ f₀ z i) 0 0 shearX0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hSf_eq, hSg_eq]; ring
        rw [hsum, dxCoord1_sum_mul _ hg0_x, dxCoord1_sum_mul _ hf0_x,
          ← dxCoord_add 1 (DifferentiableAt.fun_sum fun i _ ↦ (hg0_x i).const_mul _)
            (DifferentiableAt.fun_sum fun i _ ↦ (hf0_x i).const_mul _)]
        exact dxCoord_congr 1 fun y ↦ by
          rw [discEnergyFlux_internalNonTranslational, WithLp.ofLp_sum, Finset.sum_apply,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.smul_apply]; ring
    rw [hesum]
    exact shear_dxCoord1_const_on_pos shearX0_pos 0 fun y hy ↦ by
      have hm := ((hasEquilibriumQuadMoments_iff split v _ _ 1 2 _ _ _).mp
        (heqm_pos y hy)).2.2.2.2.2.1 1
      simpa [shearU_coord] using hm
  have hflx : ∀ β : Fin 2, discEnergyFlux split v Sf Sg β =
      if β = 1 then 7 / 2 else 0 := fun β ↦ by
    have hflx_eq : discEnergyFlux split v Sf Sg β =
        dxCoord 1 (fun z ↦ discMoment2Energy split v (f₀ z) (g₀ z) 1 β) 0 0 shearX0 := by
      cases split
      · rw [discEnergyFlux_totalEnergy_apply, discM1_apply]
        simp_rw [hSg_eq, ← mul_assoc, dxCoord1_sum_mul _ hg0_x]
        exact dxCoord_congr 1 fun y ↦ by
          rw [discMoment2Energy_totalEnergy, discM2_def]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [discEnergyFlux_internalNonTranslational_apply, discM1_apply,
          discM3Contracted_eq_sum_diag]
        simp_rw [discM3_def, hSf_eq, hSg_eq, ← mul_assoc, dxCoord1_sum_mul _ hg0_x]
        have hfpart : (1 / 2 : ℝ) * ∑ γ : Fin 2, ∑ i : Fin Q,
              v i β * v i γ * v i γ * v i 1 * dxCoord 1 (fun z ↦ f₀ z i) 0 0 shearX0 =
            dxCoord 1 (fun z ↦ (1 / 2 : ℝ) * ∑ γ : Fin 2,
              ∑ i : Fin Q, (v i 1 * v i β * v i γ * v i γ) * f₀ z i) 0 0 shearX0 := by
          have h1 : ∀ γ : Fin 2,
              ∑ i : Fin Q, v i β * v i γ * v i γ * v i 1 *
                dxCoord 1 (fun z ↦ f₀ z i) 0 0 shearX0 =
                dxCoord 1 (fun z ↦ ∑ i : Fin Q, (v i 1 * v i β * v i γ * v i γ) * f₀ z i)
                  0 0 shearX0 := fun γ ↦ by
            have hmul : ∑ i : Fin Q, v i β * v i γ * v i γ * v i 1 *
                  dxCoord 1 (fun z ↦ f₀ z i) 0 0 shearX0 =
                ∑ i : Fin Q, (v i 1 * v i β * v i γ * v i γ) *
                  dxCoord 1 (fun z ↦ f₀ z i) 0 0 shearX0 :=
              Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hmul, dxCoord1_sum_mul _ hf0_x]
          simp_rw [h1]
          rw [← dxCoord_sum 1 Finset.univ
              (H := fun γ z ↦ ∑ i : Fin Q, (v i 1 * v i β * v i γ * v i γ) * f₀ z i)
              fun γ _ ↦ DifferentiableAt.fun_sum fun i _ ↦ (hf0_x i).const_mul _,
            ← dxCoord_const_mul 1 (1 / 2 : ℝ)
              (F := fun z ↦ ∑ γ : Fin 2, ∑ i : Fin Q,
                (v i 1 * v i β * v i γ * v i γ) * f₀ z i)
              (DifferentiableAt.fun_sum fun γ _ ↦ DifferentiableAt.fun_sum fun i _ ↦
                (hf0_x i).const_mul _)]
        rw [hfpart, ← dxCoord_add 1
          (F := fun z ↦ ∑ i : Fin Q, v i β * v i 1 * g₀ z i)
          (G := fun z ↦ (1 / 2 : ℝ) * ∑ γ : Fin 2,
            ∑ i : Fin Q, (v i 1 * v i β * v i γ * v i γ) * f₀ z i)
          (DifferentiableAt.fun_sum fun i _ ↦ (hg0_x i).const_mul _)
          ((DifferentiableAt.fun_sum fun γ _ ↦ DifferentiableAt.fun_sum fun i _ ↦
            (hf0_x i).const_mul _).const_mul _)]
        exact dxCoord_congr 1
          (G := fun z ↦ discMoment2Energy .internalNonTranslational v (f₀ z) (g₀ z) 1 β)
          fun y ↦ by
            rw [discMoment2Energy_internalNonTranslational, discM2_def]
            congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ by ring
            · simp_rw [discM4_def]
    rw [hflx_eq]
    fin_cases β
    · exact shear_dxCoord1_const_on_pos shearX0_pos 0 fun y hy ↦ by
        have hm := ((hasEquilibriumQuadMoments_iff split v _ _ 1 2 _ _ _).mp
          (heqm_pos y hy)).2.2.2.2.2.2 1 0
        simpa [shearU_coord, shear_p_val hy] using hm
    · have hform : (fun y ↦ discMoment2Energy split v (f₀ (0, 0, y))
          (g₀ (0, 0, y)) 1 1) =ᶠ[𝓝 shearX0]
          fun y ↦ 6 + 3 * y 1 + (1 / 2 : ℝ) * y 1 ^ 2 :=
        shear_pos_nhds.mono fun y hy ↦ by
          have hm := ((hasEquilibriumQuadMoments_iff split v _ _ 1 2 _ _ _).mp
            (heqm_pos y hy)).2.2.2.2.2.2 1 1
          dsimp only
          rw [hm, shear_p_val hy, shearU_coord]
          simp only [one_ne_zero, ↓reduceIte, mul_zero, zero_add, mul_one, one_mul]
          exact shear_totalEnergy_val hy
      dsimp
      rw [dxCoord_congr_nhds 1 (F := fun z ↦ discMoment2Energy split v (f₀ z) (g₀ z) 1 1)
        (G := fun z ↦ 6 + 3 * z.2.2 1 + (1 / 2 : ℝ) * z.2.2 1 ^ 2) hform]
      have hG : HasDerivAt (fun s : ℝ ↦ 6 + 3 * s + (1 / 2 : ℝ) * s ^ 2)
          (3 + shearX0 1) (shearX0 1) := by
        have h1 := (hasDerivAt_const (shearX0 1) 6).add
          ((hasDerivAt_id (shearX0 1)).const_mul 3 |>.congr_deriv (mul_one 3))
        have h2 := ((hasDerivAt_pow 2 (shearX0 1)).const_mul (1 / 2 : ℝ)).congr_deriv
          (by ring : (1 / 2 : ℝ) * (2 * shearX0 1 ^ 1) = shearX0 1)
        exact (h1.add h2).congr_deriv (by ring)
      simpa [shearX0_coord1] using (shear_dxCoord_comp1
        (F := fun z ↦ 6 + 3 * z.2.2 1 + (1 / 2 : ℝ) * z.2.2 1 ^ 2)
        (t₁ := 0) (t₂ := 0) (x := shearX0)
        (G := fun s ↦ 6 + 3 * s + (1 / 2 : ℝ) * s ^ 2) (fun _ ↦ rfl) hG 1).trans (by norm_num)
  exact ⟨hf0_t1, hg0_t1, heqm_t1, heqm_x, hm0, hm1, hm2, htr, hen, hflx⟩

/-- First-order `y`-moment of the Split-II `g₀` streaming term on D2Q25 at `(0, 0, shearX0)`. -/
theorem splitII_d2q25_m1_sg_one
    (g₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin 25 → ℝ)
    (hg0_eq : ∀ y, g₀ (0, 0, y) = gEqGradPop .internalNonTranslational 2 d2q25Nodes d2q25Weights
      (shearRho (0, 0, y)) (shearU (0, 0, y)) 1 2 (shearT (0, 0, y)) 1)
    (hg0_dep : ∀ z w, z.2.2 1 = w.2.2 1 → g₀ z = g₀ w)
    (hg0_x : ∀ i : Fin 25, DifferentiableAt ℝ (fun y ↦ g₀ (0, 0, y) i) shearX0) :
    let Sg : Fin 25 → ℝ := fun i ↦ dt1 (fun z ↦ g₀ z i) 0 0 shearX0 +
      ∑ α : Fin 2, d2q25Nodes i α * dxCoord α (fun z ↦ g₀ z i) 0 0 shearX0
    discM1 d2q25Nodes Sg 1 = 1 := by
  intro Sg
  have hSg : ∀ i, Sg i = d2q25Nodes i 1 * dxCoord 1 (fun z ↦ g₀ z i) 0 0 shearX0 := fun i ↦ by
    dsimp only [Sg]
    rw [dt1_congr (G := fun _ ↦ g₀ (0, 0, shearX0) i) fun s ↦
        congrFun (hg0_dep (s, 0, shearX0) (0, 0, shearX0) rfl) i, dt1_const, zero_add,
      Fin.sum_univ_two, shear_dxCoord0_const (hg0_x i) fun y hy ↦
        congrFun (hg0_dep (0, 0, y) (0, 0, shearX0) hy) i, mul_zero, zero_add]
  rw [discM1_apply]; simp_rw [hSg, ← mul_assoc, dxCoord1_sum_mul _ hg0_x]
  have hform : (fun y ↦ ∑ i : Fin 25, d2q25Nodes i 1 * d2q25Nodes i 1 * g₀ (0, 0, y) i) =ᶠ[𝓝
      shearX0]
      fun y ↦ 2 + y 1 :=
    shear_pos_nhds.mono fun y hy ↦ by
      have hQ : ∀ c : Fin 2, 1 ≤ ![5, 5] c := fun c ↦ by fin_cases c <;> decide
      have hdeg : ∀ c : Fin 2, 2 + 2 ≤ 2 * ![5, 5] c - 1 :=
        fun c ↦ by fin_cases c <;> dsimp <;> omega
      have hg := (d2q25_sum_eq_gh 2 2 _ ![1, 1]).trans
        (gEq_gradHermiteExpansion_moment_exact .internalNonTranslational ![5, 5] le_rfl hQ hdeg
          (shearRho (0, 0, y)) (shearU (0, 0, y)) one_pos 2 (shearT (0, 0, y)) one_pos ![1, 1])
      simp only [d2q25ScaledNodes_one] at hg
      dsimp only
      rw [show ∑ i : Fin 25, d2q25Nodes i 1 * d2q25Nodes i 1 * g₀ (0, 0, y) i =
        ∑ i : Fin 25, (∏ j : Fin 2, d2q25Nodes i (![1, 1] j)) * g₀ (0, 0, y) i from
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one], hg0_eq y]
      simpa only [gEqGradPop_apply, one_mul] using
        hg.trans ((gEqMomentTensor_internalNonTranslational_two 2 _ _ one_pos 2 hy 1 1).trans (by
          rw [shearU_coord]; simp; field_simp [hy.ne']; ring))
  rw [dxCoord_congr_nhds 1
    (F := fun z ↦ ∑ i : Fin 25, d2q25Nodes i 1 * d2q25Nodes i 1 * g₀ z i)
    (G := fun z ↦ 2 + z.2.2 1) hform]
  simpa using shear_dxCoord_comp1 (F := fun z ↦ 2 + z.2.2 1) (t₁ := 0) (t₂ := 0) (x := shearX0)
    (G := fun s ↦ 2 + s) (fun _ ↦ rfl)
    ((hasDerivAt_const (shearX0 1) 2).add (hasDerivAt_id (shearX0 1))) 1

/-! ### 2. Table-1 perturbation reduction and Chapman--Enskog branch assembly -/

/-- Reduces `HasDiscTable1Moments` to zero-centered moment conditions on the perturbations. -/
theorem table1_of_zero_eq {d Q : ℕ} (split : EnergySplit) (Pr ε : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (f₀ g₀ f₁ g₁ fStar₁ gStar₁ : Fin Q → ℝ) :
    (if Pr < 1 then
      match split with
      | .totalEnergy =>
          (discM0 fStar₁ = 0 ∧ discM1 v fStar₁ = 0 ∧
           (∀ α β, discM2 v fStar₁ α β = 0) ∧ (∀ α β γ, discM3 v fStar₁ α β γ = 0)) ∧
          (discM0 gStar₁ = 0 ∧ (∀ α, discM1 v gStar₁ α =
             discM1 v g₁ α - ∑ β, u β * discM2 v f₁ β α) ∧ (∀ α β, discM2 v gStar₁ α β = 0))
      | .internalNonTranslational =>
          (discM0 fStar₁ = 0 ∧ discM1 v fStar₁ = 0 ∧ (∀ α β, discM2 v fStar₁ α β = 0) ∧
           (∀ α, discM3Contracted v fStar₁ α =
             discM3Contracted v f₁ α - 2 * ∑ β, u β * discM2 v f₁ β α) ∧
           (∀ α β γ δ, discM4 v fStar₁ α β γ δ = 0)) ∧
          (discM0 gStar₁ = 0 ∧ discM1 v gStar₁ = discM1 v g₁ ∧ (∀ α β, discM2 v gStar₁ α β = 0))
    else if 1 < Pr then
      match split with
      | .totalEnergy =>
          (discM0 fStar₁ = 0 ∧ discM1 v fStar₁ = 0 ∧
           (∀ α β, discM2 v fStar₁ α β = discM2 v f₁ α β) ∧
           (∀ α β γ, discM3 v fStar₁ α β γ = 0)) ∧
          (discM0 gStar₁ = 0 ∧ (∀ α, discM1 v gStar₁ α = ∑ β, u β * discM2 v f₁ β α) ∧
           (∀ α β, discM2 v gStar₁ α β = 0))
      | .internalNonTranslational =>
          (discM0 fStar₁ = 0 ∧ discM1 v fStar₁ = 0 ∧
           (∀ α β, discM2 v fStar₁ α β = discM2 v f₁ α β -
             (if α = β then (1 : ℝ) else 0) / (d : ℝ) * discTraceM2 v f₁) ∧
           (∀ α, discM3Contracted v fStar₁ α = 2 * ∑ β, u β *
             (discM2 v f₁ β α - (if β = α then (1 : ℝ) else 0) / (d : ℝ) * discTraceM2 v f₁)) ∧
           (∀ α β γ δ, discM4 v fStar₁ α β γ δ = 0)) ∧
          (discM0 gStar₁ = 0 ∧ discM1 v gStar₁ = 0 ∧ (∀ α β, discM2 v gStar₁ α β = 0))
    else fStar₁ = 0 ∧ gStar₁ = 0) →
    HasDiscTable1Moments split Pr v u (f₀ + ε • f₁) (g₀ + ε • g₁) f₀ g₀
      (f₀ + ε • fStar₁) (g₀ + ε • gStar₁) := by
  intro h
  have hm0 : ∀ b a : Fin Q → ℝ, discM0 (b + ε • a) = discM0 b + ε * discM0 a := fun b a ↦ by
    simp [discM0_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hm1 : ∀ b a : Fin Q → ℝ, discM1 v (b + ε • a) = discM1 v b + ε • discM1 v a :=
    fun b a ↦ by
      ext α; simp [discM1_apply, mul_add, Finset.sum_add_distrib, mul_left_comm (v _ α) ε,
        ← Finset.mul_sum]
  have hm2 : ∀ (b a : Fin Q → ℝ) α β,
      discM2 v (b + ε • a) α β = discM2 v b α β + ε * discM2 v a α β :=
    fun b a α β ↦ by simp [discM2_def, mul_add, Finset.sum_add_distrib,
      mul_left_comm (v _ α * v _ β) ε, ← Finset.mul_sum]
  have htr : ∀ b a : Fin Q → ℝ, discTraceM2 v (b + ε • a) = discTraceM2 v b + ε * discTraceM2 v a :=
    fun b a ↦ by simp [discTraceM2_def, hm2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hm3 : ∀ (a : Fin Q → ℝ) α β γ, discM3 v (f₀ + ε • a) α β γ =
      discM3 v f₀ α β γ + ε * discM3 v a α β γ := fun a α β γ ↦ by
    simp [discM3_def, mul_add, Finset.sum_add_distrib, mul_left_comm (v _ α * v _ β * v _ γ) ε,
      ← Finset.mul_sum]
  have hm3c : ∀ (a : Fin Q → ℝ) α, discM3Contracted v (f₀ + ε • a) α =
      discM3Contracted v f₀ α + ε * discM3Contracted v a α := fun a α ↦ by
    simp [discM3Contracted_def, mul_add, Finset.sum_add_distrib,
      mul_left_comm (v _ α * ‖v _‖ ^ 2) ε, ← Finset.mul_sum]
  have hm4 : ∀ (a : Fin Q → ℝ) α β γ δ, discM4 v (f₀ + ε • a) α β γ δ =
      discM4 v f₀ α β γ δ + ε * discM4 v a α β γ δ := fun a α β γ δ ↦ by
    simp [discM4_def, mul_add, Finset.sum_add_distrib,
      mul_left_comm (v _ α * v _ β * v _ γ * v _ δ) ε, ← Finset.mul_sum]
  rw [hasDiscTable1Moments_def]
  rcases lt_trichotomy Pr 1 with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte] at h ⊢
    cases split <;> dsimp at h ⊢
    · rcases h with ⟨⟨h0, h1, h2, h3⟩, ⟨g0, g1, g2⟩⟩
      refine ⟨⟨by rw [hm0, h0, mul_zero, add_zero], by rw [hm1, h1, smul_zero, add_zero],
        fun α β ↦ by rw [hm2, h2, mul_zero, add_zero],
        fun α β γ ↦ by rw [hm3, h3, mul_zero, add_zero]⟩,
        ⟨by rw [hm0, g0, mul_zero, add_zero], fun α ↦ ?_,
          fun α β ↦ by rw [hm2, g2, mul_zero, add_zero]⟩⟩
      have h1a := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) (hm1 g₀ g₁)
      have h1s := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) (hm1 g₀ gStar₁)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1a h1s
      rw [h1s, h1a, g1 α]
      simp_rw [hm2, add_sub_cancel_left, mul_left_comm (u _) ε, ← Finset.mul_sum]; ring
    · rcases h with ⟨⟨h0, h1, h2, h3, h4⟩, ⟨g0, g1, g2⟩⟩
      refine ⟨⟨by rw [hm0, h0, mul_zero, add_zero], by rw [hm1, h1, smul_zero, add_zero],
        fun α β ↦ by rw [hm2, h2, mul_zero, add_zero], fun α ↦ ?_,
        fun α β γ δ ↦ by rw [hm4, h4, mul_zero, add_zero]⟩,
        ⟨by rw [hm0, g0, mul_zero, add_zero], by rw [hm1, hm1, g1],
          fun α β ↦ by rw [hm2, g2, mul_zero, add_zero]⟩⟩
      rw [hm3c, hm3c, h3 α]
      simp_rw [hm2, add_sub_cancel_left, mul_left_comm (u _) ε, ← Finset.mul_sum]; ring
  · simp only [lt_irrefl, ↓reduceIte] at h ⊢; cases split <;> dsimp at h ⊢ <;> simp [h.1, h.2]
  · simp only [hgt.asymm, hgt, ↓reduceIte] at h ⊢
    cases split <;> dsimp at h ⊢
    · rcases h with ⟨⟨h0, h1, h2, h3⟩, ⟨g0, g1, g2⟩⟩
      refine ⟨⟨by rw [hm0, h0, mul_zero, add_zero], by rw [hm1, h1, smul_zero, add_zero],
        fun α β ↦ by rw [hm2, hm2, h2], fun α β γ ↦ by rw [hm3, h3, mul_zero, add_zero]⟩,
        ⟨by rw [hm0, g0, mul_zero, add_zero], fun α ↦ ?_,
          fun α β ↦ by rw [hm2, g2, mul_zero, add_zero]⟩⟩
      have h1s := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) (hm1 g₀ gStar₁)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1s
      rw [h1s, g1 α]
      simp_rw [hm2, add_sub_cancel_left, mul_left_comm (u _) ε, ← Finset.mul_sum]
    · rcases h with ⟨⟨h0, h1, h2, h3, h4⟩, ⟨g0, g1, g2⟩⟩
      refine ⟨⟨by rw [hm0, h0, mul_zero, add_zero], by rw [hm1, h1, smul_zero, add_zero],
        fun α β ↦ ?_, fun α ↦ ?_, fun α β γ δ ↦ by rw [hm4, h4, mul_zero, add_zero]⟩,
        ⟨by rw [hm0, g0, mul_zero, add_zero], by rw [hm1, g1, smul_zero, add_zero],
          fun α β ↦ by rw [hm2, g2, mul_zero, add_zero]⟩⟩
      · rw [hm2, hm2, htr, add_sub_cancel_left, h2 α β]; ring
      · rw [hm3c, h3 α]; simp_rw [hm2, htr, add_sub_cancel_left]
        rw [show ε * (2 * ∑ β : Fin d, u β * (discM2 v f₁ β α -
              (if β = α then (1 : ℝ) else 0) / (d : ℝ) * discTraceM2 v f₁)) =
            2 * ∑ β : Fin d, u β * (ε * discM2 v f₁ β α -
              (if β = α then (1 : ℝ) else 0) / (d : ℝ) * (ε * discTraceM2 v f₁)) from by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun β _ ↦ by ring]

private lemma conserved_of_zero_pert {d Q : ℕ} (hd : 0 < d) (split : EnergySplit) (Pr : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (E : ℝ)
    (f₀ g₀ f₁ g₁ fStar₁ gStar₁ : Fin Q → ℝ)
    (hf0 : discM0 f₀ = ρ) (hf1 : discM1 v f₀ = ρ • u) (he0 : discEnergy split v f₀ g₀ = E)
    (hm0 : discM0 f₁ = 0) (hm1 : discM1 v f₁ = 0) (he1 : discEnergy split v f₁ g₁ = 0)
    (htab : HasDiscTable1Moments split Pr v u (f₀ + (1 : ℝ) • f₁) (g₀ + (1 : ℝ) • g₁)
      f₀ g₀ (f₀ + (1 : ℝ) • fStar₁) (g₀ + (1 : ℝ) • gStar₁)) :
    HasDiscConservedMoments split ρ u E v (f₀ + (1 : ℝ) • f₁) (g₀ + (1 : ℝ) • g₁)
      f₀ g₀ (f₀ + (1 : ℝ) • fStar₁) (g₀ + (1 : ℝ) • gStar₁) := by
  refine hasDiscTable1Moments_conserved hd split Pr ρ u E v _ _ _ _ _ _ ?_ hf0 ?_ hf1 ?_ he0 htab
  · rw [discM0_def]
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Finset.sum_add_distrib,
      ← discM0_def]
    rw [hf0, hm0, add_zero]
  · ext α; have hα := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) hm1
    have hfα := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) hf1
    simp only [discM1_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul] at hα hfα ⊢
    simp [mul_add, Finset.sum_add_distrib, hα, hfα]
  · cases split
    · rw [discEnergy_totalEnergy] at he0 he1 ⊢
      rw [discM0_def]
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Finset.sum_add_distrib,
        ← discM0_def]
      rw [he0, he1, add_zero]
    · rw [discEnergy_internalNonTranslational] at he0 he1 ⊢
      have hm0g : discM0 (g₀ + (1 : ℝ) • g₁) = discM0 g₀ + discM0 g₁ := by
        simp [discM0_def, Finset.sum_add_distrib]
      have htr : discTraceM2 v (f₀ + (1 : ℝ) • f₁) = discTraceM2 v f₀ + discTraceM2 v f₁ := by
        simp [discTraceM2_def, discM2_def, mul_add, Finset.sum_add_distrib]
      linarith

/-- Order-`ε` Euler recovery and order-`ε²` NSF fluxes for a steady shear witness branch. -/
theorem shear_ce_branch (split : EnergySplit) {Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin 2))
    (f₀ g₀ fStar₁ gStar₁ f₁ g₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → Fin Q → ℝ)
    (Pr τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hPr1 : Pr = 1 → τ₁ = τ₂)
    (hf0_t1 : ∀ i, DifferentiableAt ℝ (fun s ↦ f₀ (s, 0, shearX0) i) 0)
    (hf0_x : ∀ i, DifferentiableAt ℝ (fun y ↦ f₀ (0, 0, y) i) shearX0)
    (hg0_t1 : ∀ i, DifferentiableAt ℝ (fun s ↦ g₀ (s, 0, shearX0) i) 0)
    (hg0_x : ∀ i, DifferentiableAt ℝ (fun y ↦ g₀ (0, 0, y) i) shearX0)
    (heqm_t1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasEquilibriumQuadMoments split v (shearRho (s, 0, shearX0))
      (shearU (s, 0, shearX0)) 1 2 (shearT (s, 0, shearX0))
      (f₀ (s, 0, shearX0)) (g₀ (s, 0, shearX0)))
    (heqm_x : ∀ᶠ y in 𝓝 shearX0, HasEquilibriumQuadMoments split v (shearRho (0, 0, y))
      (shearU (0, 0, y)) 1 2 (shearT (0, 0, y)) (f₀ (0, 0, y)) (g₀ (0, 0, y)))
    (hf1_def : ∀ i, f₁ (0, 0, shearX0) i = -τ₁ * (dt1 (fun z ↦ f₀ z i) 0 0 shearX0 +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ f₀ z i) 0 0 shearX0) +
      (1 - τ₁ / τ₂) * fStar₁ (0, 0, shearX0) i)
    (hg1_def : ∀ i, g₁ (0, 0, shearX0) i = -τ₁ * (dt1 (fun z ↦ g₀ z i) 0 0 shearX0 +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ g₀ z i) 0 0 shearX0) +
      (1 - τ₁ / τ₂) * gStar₁ (0, 0, shearX0) i)
    (htab : HasDiscTable1Moments split Pr v (shearU (0, 0, shearX0))
      (f₀ (0, 0, shearX0) + (1 : ℝ) • f₁ (0, 0, shearX0))
      (g₀ (0, 0, shearX0) + (1 : ℝ) • g₁ (0, 0, shearX0))
      (f₀ (0, 0, shearX0)) (g₀ (0, 0, shearX0))
      (f₀ (0, 0, shearX0) + (1 : ℝ) • fStar₁ (0, 0, shearX0))
      (g₀ (0, 0, shearX0) + (1 : ℝ) • gStar₁ (0, 0, shearX0)))
    (hm0_1 : discM0 (f₁ (0, 0, shearX0)) = 0) (hm1_1 : discM1 v (f₁ (0, 0, shearX0)) = 0)
    (he_1 : discEnergy split v (f₁ (0, 0, shearX0)) (g₁ (0, 0, shearX0)) = 0) :
    let pField : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ pressure (shearRho z) 1 (shearT z)
    SatisfiesEulerOrder1 1 2 shearRho shearT shearU 0 0 shearX0 ∧
    HasDiscConservedMoments split (shearRho (0, 0, shearX0)) (shearU (0, 0, shearX0))
      (totalEnergy (shearRho (0, 0, shearX0)) 2 (shearT (0, 0, shearX0))
        (shearU (0, 0, shearX0))) v
      (f₀ (0, 0, shearX0) + (1 : ℝ) • f₁ (0, 0, shearX0))
      (g₀ (0, 0, shearX0) + (1 : ℝ) • g₁ (0, 0, shearX0))
      (f₀ (0, 0, shearX0)) (g₀ (0, 0, shearX0))
      (f₀ (0, 0, shearX0) + (1 : ℝ) • fStar₁ (0, 0, shearX0))
      (g₀ (0, 0, shearX0) + (1 : ℝ) • gStar₁ (0, 0, shearX0)) ∧
    (∀ α β : Fin 2, discM2 v (f₁ (0, 0, shearX0)) α β =
      nsStressTensor Pr τ₁ τ₂ 1 2 pField shearU 0 0 shearX0 α β) ∧
    (∀ β : Fin 2, discHeatFlux split v (shearU (0, 0, shearX0))
        (f₁ (0, 0, shearX0)) (g₁ (0, 0, shearX0)) β =
      fourierHeatFlux Pr τ₁ τ₂ 1 2 pField shearT 0 0 shearX0 β) ∧
    (∀ β : Fin 2, discEnergyFlux split v (f₁ (0, 0, shearX0)) (g₁ (0, 0, shearX0)) β =
      nsfEnergyFlux Pr τ₁ τ₂ 1 2 pField shearT shearU 0 0 shearX0 β) ∧
    f₁ (0, 0, shearX0) ≠ 0 ∧
    nsStressTensor Pr τ₁ τ₂ 1 2 pField shearU 0 0 shearX0 0 1 ≠ 0 ∧
    fourierHeatFlux Pr τ₁ τ₂ 1 2 pField shearT 0 0 shearX0 1 ≠ 0 ∧
    nsfEnergyFlux Pr τ₁ τ₂ 1 2 pField shearT shearU 0 0 shearX0 1 ≠ 0 := by
  intro pField
  have heqm0 := (hasEquilibriumQuadMoments_iff split v _ _ 1 2 _ _ _).mp heqm_t1.self_of_nhds
  have hf1_0 : discM1 v (f₀ (0, 0, shearX0)) =
    shearRho (0, 0, shearX0) • shearU (0, 0, shearX0) := by
    ext α; rw [heqm0.2.1 α, PiLp.smul_apply, smul_eq_mul]
  have hcons := conserved_of_zero_pert (by decide) split Pr v _ _ _ _ _ _ _ _ _ heqm0.1 hf1_0
    heqm0.2.2.2.2.1 hm0_1 hm1_1 he_1 htab
  have hf1_eq : ∀ i, dt1 (fun z ↦ f₀ z i) 0 0 shearX0 +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ f₀ z i) 0 0 shearX0 =
      -(1 / τ₁) * f₁ (0, 0, shearX0) i + (1 / τ₁ - 1 / τ₂) * fStar₁ (0, 0, shearX0) i :=
    fun i ↦ by rw [hf1_def i]; field_simp [hτ₁.ne', hτ₂.ne']; ring
  have hg1_eq : ∀ i, dt1 (fun z ↦ g₀ z i) 0 0 shearX0 +
      ∑ α : Fin 2, v i α * dxCoord α (fun z ↦ g₀ z i) 0 0 shearX0 =
      -(1 / τ₁) * g₁ (0, 0, shearX0) i + (1 / τ₁ - 1 / τ₂) * gStar₁ (0, 0, shearX0) i :=
    fun i ↦ by rw [hg1_def i]; field_simp [hτ₁.ne', hτ₂.ne']; ring
  have heul := disc_table1_ce_order1_euler (by decide) split Pr τ₁ τ₂ 1 one_ne_zero 1 2 v
    shearRho shearT shearU f₀ g₀ f₁ g₁ fStar₁ gStar₁ 0 0 shearX0 hf0_t1 hf0_x hg0_t1 hg0_x
    heqm_t1 heqm_x hf1_eq hg1_eq htab hcons
  have hnsf := disc_table1_ce_nsf_fluxes (by decide) split Pr τ₁ τ₂ 1 hτ₁.ne' hτ₂.ne' hPr1
    one_ne_zero (by norm_num) v shearRho shearT shearU f₀ g₀ f₁ g₁ fStar₁ gStar₁ 0 0 shearX0
    shear_c1 hf0_t1 hf0_x hg0_t1 hg0_x heqm_t1 heqm_x hf1_eq hg1_eq htab hcons
  obtain ⟨_, hne_s, _, hne_qf, _, hne_fl⟩ := shear_flux_values Pr τ₁ τ₂ hτ₁ hτ₂
  have hm2 : ∀ α β : Fin 2, discM2 v (f₁ (0, 0, shearX0)) α β =
      nsStressTensor Pr τ₁ τ₂ 1 2 pField shearU 0 0 shearX0 α β := fun α β ↦ by
    rcases le_or_gt Pr 1 with hPr | hPr
    · exact hnsf.2.1 (Or.inl hPr) α β
    · cases split
      · exact hnsf.2.1 (Or.inr (Or.inl rfl)) α β
      · have htr0 := hnsf.2.2.1 rfl hPr
        rw [shear_divVec_zero, mul_zero, neg_zero] at htr0
        have htl := hnsf.1 α β
        rw [discTracelessM2_def, htr0, shear_nsStress_trace_zero] at htl; linarith
  have hflx : ∀ β : Fin 2, discEnergyFlux split v (f₁ (0, 0, shearX0)) (g₁ (0, 0, shearX0)) β =
      nsfEnergyFlux Pr τ₁ τ₂ 1 2 pField shearT shearU 0 0 shearX0 β := fun β ↦ by
    cases split
    · exact hnsf.2.2.2.2 (Or.inr (Or.inl rfl)) β
    · have hq := hnsf.2.2.2.1 β
      rw [discHeatFlux_def] at hq; simp_rw [hm2] at hq
      rw [nsfEnergyFlux_apply, ← hq, viscousHeatingVec_apply]; ring
  have hf_ne : f₁ (0, 0, shearX0) ≠ 0 := fun h ↦ by
    have hz : discM2 v (f₁ (0, 0, shearX0)) 0 1 = 0 := by simp [discM2_def, h]
    rw [hm2 0 1] at hz; exact hne_s hz
  exact ⟨heul, hcons, hm2, hnsf.2.2.2.1, hflx, hf_ne, hne_s, hne_qf, hne_fl⟩

end Papers.arxiv_2510_04197
