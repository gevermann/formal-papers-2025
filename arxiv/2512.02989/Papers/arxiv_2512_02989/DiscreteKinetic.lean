module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.KineticFlux
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Papers.arxiv_2512_02989.Models

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Kinetic Relaxation Schemes on Networks (`arXiv:2512.02989v1`, Sections 4.1–4.3)

Formalization of Sections 4.1–4.3 (`\label{Section:Discrete_Kinetic}`, `main_Tenna.tex:382-698`)
of Tommaso Tenna (2025), *Relaxation Schemes for Flows in Networks: Application to Shallow Water
and Blood Flow Equations* (`arXiv:2512.02989v1`), built directly on canonical
`PaperLib.NumericalAnalysis.FiniteVolume` carriers (`LaxFriedrichs`, `RiemannSolver`,
`KineticFlux`).

## Main declarations

* `maxwellian1`, `maxwellian2`, `maxwellian1_add_maxwellian2`,
  `vel_smul_maxwellian1_add_maxwellian2`, `eq_maxwellians_of_compatible`: two-velocity BGK
  Maxwellians, compatibility, and uniqueness.
* `exactKineticRiemann`, `exactKineticRiemann_zero_subsonic`,
  `kineticInterfaceFlux_subsonic_eq_hllStarFlux`, `kineticFlux_symm_eq_laxFriedrichsFlux`,
  `kineticRelaxationStep_eq_conservativeUpdate`: exact kinetic Riemann solver and equivalence
  of the relaxation step with the conservative HLL / Lax–Friedrichs finite-volume update.
* `reflectiveGhost`, `laxFriedrichsFlux_reflectiveGhost_mass`,
  `laxFriedrichsFlux_sw_reflectiveGhost_mass`, `laxFriedrichsFlux_bf_reflectiveGhost_mass`:
  no-flux boundary ghost cells.
* `phiL`, `phiR`, `phiLMom`, `phiRMom`, `junctionSolveSW`, `junctionSolveSW_spec`,
  `junctionSolveSW_unique`, `junctionSolveSW_massFlux_eq`: 2-canal relaxation junction solver
  and mass/momentum Maxwellian compatibility residuals.
* `reconstructSWStates`, `swWellBalancedSource`, `bfHydrostaticRadiusLeft`,
  `bfHydrostaticRadiusRight`, `bfHydrostaticAreaLeft`, `bfHydrostaticAreaRight`,
  `bfDelestreFlux`, `reconstructBFStates`, `reconstructBFStates_eternal_rest`,
  `bfWellBalancedSource`, `bfHydrostaticArea_eternal_rest`:
  Audusse–Perthame and Delestre–Lagrée hydrostatic reconstructions.

## Source correspondence

Formalizes Sections 4.1–4.3 (`main_Tenna.tex:382-698`):
* `\label{Compatibility_Conditions}`, `\label{Relaxation_Final}`:
  `maxwellian1`, `maxwellian2`, `maxwellian1_add_maxwellian2`,
  `vel_smul_maxwellian1_add_maxwellian2`, `eq_maxwellians_of_compatible`, `exactKineticRiemann`,
  `kineticInterfaceFlux_subsonic_eq_hllStarFlux`, `kineticFlux_symm_eq_laxFriedrichsFlux`,
  `kineticRelaxationStep_eq_conservativeUpdate`.
* `\label{boundary_ingoing_discrete}`, `\label{Phi_functions}`:
  `reflectiveGhost`, `laxFriedrichsFlux_reflectiveGhost_mass`, `phiL`, `phiR`, `phiLMom`,
  `phiRMom`, `phiLMom_eq_zero_iff_maxwellian2`, `phiRMom_eq_zero_iff_maxwellian1`,
  `junctionSolveSW`, `junctionSolveSW_spec`, `junctionSolveSW_unique`,
  `junctionSolveSW_massFlux_eq`.
* `\label{Section:Well_Balanced}`, `\label{Source_Term_WB_Arterial}`:
  `reconstructSWStates`, `reconstructSWStates_lake_at_rest`, `swWellBalancedSource`,
  `bfHydrostaticRadiusLeft`, `bfHydrostaticRadiusRight`, `bfHydrostaticAreaLeft`,
  `bfHydrostaticAreaRight`, `bfHydrostaticArea_eternal_rest`, `bfDelestreFlux`,
  `reconstructBFStates`, `reconstructBFStates_eternal_rest`, `bfWellBalancedSource`.

## Formalization notes

* In `main_Tenna.tex:478`, the subsonic HLL/kinetic flux numerator
  swaps `F(U⁺)` and `F(U⁻)` (`λ₂ F(U⁺) - λ₁ F(U⁻)` instead of `λ₂ F(U⁻) - λ₁ F(U⁺)`) and line
  479 writes `F(U⁻)` instead of `F(U⁺)` when `λ₂ < 0` (`counterexample_hll_numerator_swap`).
* In `main_Tenna.tex:570,586`, the outgoing-canal Maxwellian relation
  has `+ q_r^* / λ_r` (and `h_r^- + q_r^- / λ_r` in line 586) instead of `- q_r^* / λ_r` and
  `h_r^+ - q_r^+ / λ_r` (`counterexample_wrong_phiR_sign`).
* In `main_Tenna.tex:575-578`, the momentum-component Maxwellian equations omit the square in
  `q² / h`, omit `g` in `(g / 2) h²`, print `h_r^-` on the incoming side, and write `+` instead of
  `-` in `M₁` on the outgoing side (`counterexample_phiMom_paper_form`).
-/

public section

noncomputable section

open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2512_02989

/-! ### 1. Two-Velocity BGK Maxwellians and Exact Kinetic Riemann Solver -/

section DiscreteKineticScheme

/-- First two-velocity BGK Maxwellian `M₁(u) = (λ₂ - λ₁)⁻¹ (λ₂ u - F(u))`. -/
def maxwellian1 (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam1 lam2 : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (lam2 - lam1)⁻¹ • (lam2 • u - F u)

/-- Second two-velocity BGK Maxwellian `M₂(u) = (λ₁ - λ₂)⁻¹ (λ₁ u - F(u))`. -/
def maxwellian2 (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam1 lam2 : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (lam1 - lam2)⁻¹ • (lam1 • u - F u)

theorem maxwellian1_def (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam1 lam2 : ℝ) (u : Fin 2 → ℝ) :
    maxwellian1 F lam1 lam2 u = (lam2 - lam1)⁻¹ • (lam2 • u - F u) := by rfl

theorem maxwellian2_def (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam1 lam2 : ℝ) (u : Fin 2 → ℝ) :
    maxwellian2 F lam1 lam2 u = (lam1 - lam2)⁻¹ • (lam1 • u - F u) := by rfl

/-- First BGK compatibility relation `M₁(u) + M₂(u) = u` whenever `λ₁ ≠ λ₂`. -/
theorem maxwellian1_add_maxwellian2 (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {lam1 lam2 : ℝ}
    (h : lam1 ≠ lam2) (u : Fin 2 → ℝ) :
    maxwellian1 F lam1 lam2 u + maxwellian2 F lam1 lam2 u = u := by
  have hne : lam2 - lam1 ≠ 0 := sub_ne_zero.mpr h.symm
  have hinv : (lam1 - lam2)⁻¹ = -(lam2 - lam1)⁻¹ := by rw [← inv_neg, neg_sub]
  apply smul_right_injective (Fin 2 → ℝ) hne
  dsimp only
  rw [smul_add, maxwellian1_def, maxwellian2_def, hinv, neg_smul,
    smul_neg, smul_smul, mul_inv_cancel₀ hne, one_smul,
    smul_smul, mul_inv_cancel₀ hne, one_smul]
  module

/-- Second BGK compatibility relation `λ₁ M₁(u) + λ₂ M₂(u) = F(u)` whenever `λ₁ ≠ λ₂`. -/
theorem vel_smul_maxwellian1_add_maxwellian2 (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {lam1 lam2 : ℝ}
    (h : lam1 ≠ lam2) (u : Fin 2 → ℝ) :
    lam1 • maxwellian1 F lam1 lam2 u + lam2 • maxwellian2 F lam1 lam2 u = F u := by
  have hne : lam2 - lam1 ≠ 0 := sub_ne_zero.mpr h.symm
  have hne' : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr h
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, maxwellian1_def,
    maxwellian2_def]
  field_simp [hne, hne']
  ring

/-- Uniqueness of compatible two-velocity BGK Maxwellians. -/
theorem eq_maxwellians_of_compatible {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {lam1 lam2 : ℝ}
    (h : lam1 ≠ lam2) {u m1 m2 : Fin 2 → ℝ} (h1 : m1 + m2 = u)
    (h2 : lam1 • m1 + lam2 • m2 = F u) :
    m1 = maxwellian1 F lam1 lam2 u ∧ m2 = maxwellian2 F lam1 lam2 u := by
  have hne : lam2 - lam1 ≠ 0 := sub_ne_zero.mpr h.symm
  have hinv : (lam1 - lam2)⁻¹ = -(lam2 - lam1)⁻¹ := by rw [← inv_neg, neg_sub]
  have hm1 : m1 = maxwellian1 F lam1 lam2 u := by
    apply smul_right_injective (Fin 2 → ℝ) hne
    dsimp only
    rw [maxwellian1_def, smul_smul, mul_inv_cancel₀ hne, one_smul, ← h2, ← h1]
    module
  have hm2 : m2 = maxwellian2 F lam1 lam2 u := by
    apply smul_right_injective (Fin 2 → ℝ) hne
    dsimp only
    rw [maxwellian2_def, hinv, neg_smul,
      smul_neg, smul_smul, mul_inv_cancel₀ hne, one_smul, ← h2, ← h1]
    module
  exact ⟨hm1, hm2⟩

/-- Symmetric choice `λ₁ = -lam, λ₂ = lam`: `maxwellian1 F (-lam) lam u`. -/
theorem maxwellian1_symm (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (u : Fin 2 → ℝ) :
    maxwellian1 F (-lam) lam u = (1 / 2 : ℝ) • (u - lam⁻¹ • F u) := by
  have h2 : (2 : ℝ) * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  apply smul_right_injective (Fin 2 → ℝ) h2
  dsimp only
  rw [maxwellian1_def, show lam - -lam = 2 * lam by ring,
    smul_smul, mul_inv_cancel₀ h2, one_smul, smul_smul, show 2 * lam * (1 / 2) = lam by ring,
    smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- Symmetric choice `λ₁ = -lam, λ₂ = lam`: `maxwellian2 F (-lam) lam u`. -/
theorem maxwellian2_symm (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (u : Fin 2 → ℝ) :
    maxwellian2 F (-lam) lam u = (1 / 2 : ℝ) • (u + lam⁻¹ • F u) := by
  have h2 : (2 : ℝ) * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  apply smul_right_injective (Fin 2 → ℝ) h2
  dsimp only
  rw [maxwellian2_def, show -lam - lam = -(2 * lam) by ring, inv_neg, neg_smul,
    smul_neg, smul_smul, mul_inv_cancel₀ h2, one_smul, smul_smul,
    show 2 * lam * (1 / 2) = lam by ring, smul_add, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  module

/-- Exact kinetic Riemann solver `R(ξ, f⁻, f⁺)` for two-velocity linear advection. -/
def exactKineticRiemann (lam1 lam2 : ℝ) (fMinus fPlus : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (ξ : ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  if ξ < lam1 then fMinus else if ξ < lam2 then (fPlus.1, fMinus.2) else fPlus

theorem exactKineticRiemann_def (lam1 lam2 : ℝ) (fMinus fPlus : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (ξ : ℝ) :
    exactKineticRiemann lam1 lam2 fMinus fPlus ξ =
      if ξ < lam1 then fMinus else if ξ < lam2 then (fPlus.1, fMinus.2) else fPlus := by rfl

/-- At `ξ = 0` in the subsonic regime `λ₁ < 0 < λ₂`, the exact kinetic Riemann solver
selects `(f₁⁺, f₂⁻)`. -/
theorem exactKineticRiemann_zero_subsonic {lam1 lam2 : ℝ} (h1 : lam1 < 0) (h2 : 0 < lam2)
    (fMinus fPlus : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    exactKineticRiemann lam1 lam2 fMinus fPlus 0 = (fPlus.1, fMinus.2) := by
  simp [exactKineticRiemann_def, not_lt.mpr h1.le, h2]

/-- Macroscopic interface flux from the exact kinetic Riemann solver in the subsonic regime
`λ₁ ≠ λ₂` coincides identically with `hllStarFlux`. -/
theorem kineticInterfaceFlux_subsonic_eq_hllStarFlux (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    {lam1 lam2 : ℝ} (h : lam1 ≠ lam2) (uMinus uPlus : Fin 2 → ℝ) :
    lam1 • maxwellian1 F lam1 lam2 uPlus + lam2 • maxwellian2 F lam1 lam2 uMinus =
      hllStarFlux lam1 lam2 uMinus uPlus (F uMinus) (F uPlus) := by
  have hne : lam2 - lam1 ≠ 0 := sub_ne_zero.mpr h.symm
  have hne' : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr h
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, maxwellian1_def,
    maxwellian2_def, hllStarFlux_def]
  field_simp [hne, hne']
  ring

/-- Symmetric-speed HLL/kinetic numerical flux coincides with `laxFriedrichsFlux`. -/
theorem kineticFlux_symm_eq_laxFriedrichsFlux (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (uMinus uPlus : Fin 2 → ℝ) :
    hllFlux (-lam) lam uMinus uPlus (F uMinus) (F uPlus) =
      laxFriedrichsFlux F lam uMinus uPlus :=
  hllFlux_symm_eq_laxFriedrichsFlux F hlam uMinus uPlus

/-- Exact equivalence between one projected discrete-kinetic BGK relaxation step and the
macroscopic Lax–Friedrichs `conservativeUpdate` for symmetric velocities `(-lam, lam)`. -/
theorem kineticRelaxationStep_eq_conservativeUpdate (dt dx : ℝ)
    (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) :
    let f1 : ℤ → Fin 2 → ℝ := fun k ↦ maxwellian1 F (-lam) lam (U k)
    let f2 : ℤ → Fin 2 → ℝ := fun k ↦ maxwellian2 F (-lam) lam (U k)
    let f1Half : Fin 2 → ℝ := f1 i + ((dt / dx) * lam) • (f1 (i + 1) - f1 i)
    let f2Half : Fin 2 → ℝ := f2 i - ((dt / dx) * lam) • (f2 i - f2 (i - 1))
    f1Half + f2Half =
      conservativeUpdate dt dx U
        (fun k ↦ laxFriedrichsFlux F lam (U k) (U (k + 1))) i := by
  intro f1 f2 f1Half f2Half
  have hf_sum : f1 i + f2 i = U i :=
    maxwellian1_add_maxwellian2 F (by linarith) (U i)
  have hfluxR :
      -lam • f1 (i + 1) + lam • f2 i =
        laxFriedrichsFlux F lam (U i) (U (i + 1)) := by
    rw [← kineticFlux_symm_eq_laxFriedrichsFlux F hlam,
      hllFlux_of_neg_of_pos (neg_lt_zero.mpr hlam) hlam,
      ← kineticInterfaceFlux_subsonic_eq_hllStarFlux F (by linarith)]
  have hfluxL :
      -lam • f1 i + lam • f2 (i - 1) =
        laxFriedrichsFlux F lam (U (i - 1)) (U i) := by
    have hi : U i = U ((i - 1) + 1) := by congr 1; omega
    have hEq :
        laxFriedrichsFlux F lam (U (i - 1)) (U i) =
          laxFriedrichsFlux F lam (U (i - 1)) (U ((i - 1) + 1)) := by
      rw [← hi]
    rw [hEq, ← kineticFlux_symm_eq_laxFriedrichsFlux F hlam,
      hllFlux_of_neg_of_pos (neg_lt_zero.mpr hlam) hlam,
      ← kineticInterfaceFlux_subsonic_eq_hllStarFlux F (by linarith)]
    simp only [f1, f2, ← hi]
  have hdiff :
      lam • (f1 (i + 1) - f1 i) - lam • (f2 i - f2 (i - 1)) =
        -(laxFriedrichsFlux F lam (U i) (U (i + 1)) -
          laxFriedrichsFlux F lam (U (i - 1)) (U i)) := by
    rw [← hfluxR, ← hfluxL]
    module
  rw [conservativeUpdate_def, show i - 1 + 1 = i from by omega]
  dsimp only [f1Half, f2Half]
  calc
    (f1 i + ((dt / dx) * lam) • (f1 (i + 1) - f1 i)) +
        (f2 i - ((dt / dx) * lam) • (f2 i - f2 (i - 1)))
      = (f1 i + f2 i) +
          (dt / dx) • (lam • (f1 (i + 1) - f1 i) - lam • (f2 i - f2 (i - 1))) := by
        rw [mul_smul, mul_smul]; module
    _ = U i - (dt / dx) •
          (laxFriedrichsFlux F lam (U i) (U (i + 1)) -
            laxFriedrichsFlux F lam (U (i - 1)) (U i)) := by
        rw [hf_sum, hdiff]; module

/-- Counterexample showing that swapping `F(U⁺)` and `F(U⁻)` in the subsonic HLL numerator
disagrees with `hllStarFlux` for unequal wave speeds `(-1, 2)`. -/
theorem counterexample_hll_numerator_swap :
    let g := (1 : ℝ)
    let uMinus : Fin 2 → ℝ := ![1, 0]
    let uPlus : Fin 2 → ℝ := ![2, 0]
    let lam1 := (-3 : ℝ)
    let lam2 := (4 : ℝ)
    let fM := swFlux g uMinus
    let fP := swFlux g uPlus
    let paperFormula :=
      (lam2 - lam1)⁻¹ • (lam2 • fP - lam1 • fM + (lam1 * lam2) • (uPlus - uMinus))
    0 < g ∧ lam1 < 0 ∧ 0 < lam2 ∧ 0 < uMinus 0 ∧ 0 < uPlus 0 ∧
      lam1 < swEigval₁ g (uMinus 0) (swVel uMinus) ∧
      swEigval₂ g (uPlus 0) (swVel uPlus) < lam2 ∧
      hllStarFlux lam1 lam2 uMinus uPlus fM fP ≠ paperFormula := by
  intro g uMinus uPlus lam1 lam2 fM fP paperFormula
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [uMinus], by norm_num [uPlus],
    ?_, ?_, ?_⟩
  · simp only [swEigval₁_def, swVel_def, uMinus, g, lam1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [swEigval₂_def, swVel_def, uPlus, g, lam2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsqrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  · intro hEq
    have h1 := congrFun hEq 1
    simp only [hllStarFlux_def, paperFormula, swFlux_one, uMinus, uPlus, fM, fP, lam1, lam2, g,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    norm_num at h1

end DiscreteKineticScheme

/-! ### 2. 2-Canal Boundary Ghost Cells and Junction Solver -/

section NetworkJunction

/-- Reflective no-flux ghost state `u_ghost = (h, -q)ᵀ`. -/
def reflectiveGhost (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 0, -u 1]

theorem reflectiveGhost_def (u : Fin 2 → ℝ) : reflectiveGhost u = ![u 0, -u 1] := by rfl

@[simp, grind =] theorem reflectiveGhost_zero (u : Fin 2 → ℝ) : reflectiveGhost u 0 = u 0 := by rfl
@[simp, grind =] theorem reflectiveGhost_one (u : Fin 2 → ℝ) : reflectiveGhost u 1 = -u 1 := by rfl

@[simp]
theorem reflectiveGhost_involutive (u : Fin 2 → ℝ) :
    reflectiveGhost (reflectiveGhost u) = u := by
  ext i; revert i; rw [Fin.forall_fin_two]; simp

/-- Exact vanishing of the Lax–Friedrichs mass flux across a reflective boundary
for any flux whose mass component equals discharge (`F u 0 = u 1`). -/
theorem laxFriedrichsFlux_reflectiveGhost_mass {F : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hF : ∀ u, F u 0 = u 1) (lam : ℝ) (u : Fin 2 → ℝ) :
    laxFriedrichsFlux F lam (reflectiveGhost u) u 0 = 0 ∧
      laxFriedrichsFlux F lam u (reflectiveGhost u) 0 = 0 := by
  constructor <;>
    simp [laxFriedrichsFlux_def, hF, reflectiveGhost_zero, reflectiveGhost_one]

/-- Reflective boundary mass-flux vanishing for shallow water. -/
theorem laxFriedrichsFlux_sw_reflectiveGhost_mass (g lam : ℝ) (u : Fin 2 → ℝ) :
    laxFriedrichsFlux (swFlux g) lam (reflectiveGhost u) u 0 = 0 ∧
      laxFriedrichsFlux (swFlux g) lam u (reflectiveGhost u) 0 = 0 :=
  laxFriedrichsFlux_reflectiveGhost_mass (swFlux_zero g) lam u

/-- Reflective boundary mass-flux vanishing for arterial blood flow. -/
theorem laxFriedrichsFlux_bf_reflectiveGhost_mass (α β ρ a₀ lam : ℝ) (u : Fin 2 → ℝ) :
    laxFriedrichsFlux (bfFlux α β ρ a₀) lam (reflectiveGhost u) u 0 = 0 ∧
      laxFriedrichsFlux (bfFlux α β ρ a₀) lam u (reflectiveGhost u) 0 = 0 :=
  laxFriedrichsFlux_reflectiveGhost_mass (bfFlux_zero α β ρ a₀) lam u

/-- Incoming-canal relaxation compatibility residual
`Φ_ℓ = (h_ℓ^* + q_ℓ^* / λ_ℓ) - (h_ℓ^- + q_ℓ^- / λ_ℓ)`. -/
def phiL (lamL : ℝ) (uLMinus uLStar : Fin 2 → ℝ) : ℝ :=
  (uLStar 0 + uLStar 1 / lamL) - (uLMinus 0 + uLMinus 1 / lamL)

/-- Outgoing-canal relaxation compatibility residual
`Φ_r = (h_r^* - q_r^* / λ_r) - (h_r^+ - q_r^+ / λ_r)`. -/
def phiR (lamR : ℝ) (uRPlus uRStar : Fin 2 → ℝ) : ℝ :=
  (uRStar 0 - uRStar 1 / lamR) - (uRPlus 0 - uRPlus 1 / lamR)

theorem phiL_def (lamL : ℝ) (uLMinus uLStar : Fin 2 → ℝ) :
    phiL lamL uLMinus uLStar = (uLStar 0 + uLStar 1 / lamL) - (uLMinus 0 + uLMinus 1 / lamL) := by
  rfl

theorem phiR_def (lamR : ℝ) (uRPlus uRStar : Fin 2 → ℝ) :
    phiR lamR uRPlus uRStar = (uRStar 0 - uRStar 1 / lamR) - (uRPlus 0 - uRPlus 1 / lamR) := by
  rfl

/-- `phiL = 0` is equivalent to the Maxwellian invariant `M₂(u_ℓ^*)₀ = M₂(u_ℓ^-)₀`. -/
theorem phiL_eq_zero_iff_maxwellian2 {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {lamL : ℝ} (hlam : lamL ≠ 0) (uLMinus uLStar : Fin 2 → ℝ) :
    phiL lamL uLMinus uLStar = 0 ↔
      maxwellian2 F (-lamL) lamL uLStar 0 = maxwellian2 F (-lamL) lamL uLMinus 0 := by
  rw [phiL_def, maxwellian2_symm F hlam, maxwellian2_symm F hlam]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hF, inv_mul_eq_div]
  constructor <;> intro h <;> linarith

/-- `phiR = 0` is equivalent to the Maxwellian invariant `M₁(u_r^*)₀ = M₁(u_r^+)₀`. -/
theorem phiR_eq_zero_iff_maxwellian1 {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {lamR : ℝ} (hlam : lamR ≠ 0) (uRPlus uRStar : Fin 2 → ℝ) :
    phiR lamR uRPlus uRStar = 0 ↔
      maxwellian1 F (-lamR) lamR uRStar 0 = maxwellian1 F (-lamR) lamR uRPlus 0 := by
  rw [phiR_def, maxwellian1_symm F hlam, maxwellian1_symm F hlam]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hF, inv_mul_eq_div]
  constructor <;> intro h <;> linarith

/-- Closed-form solution `(h^*, q^*)ᵀ` to the 2-canal shallow water relaxation junction system
(`q_ℓ^* = q_r^*, h_ℓ^* = h_r^*, Φ_ℓ(u_ℓ^*) = 0, Φ_r(u_r^*) = 0`). -/
def junctionSolveSW (lamL lamR : ℝ) (uLMinus uRPlus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let a := uLMinus 0 + uLMinus 1 / lamL
  let b := uRPlus 0 - uRPlus 1 / lamR
  ![(lamL * a + lamR * b) / (lamL + lamR), (lamL * lamR * (a - b)) / (lamL + lamR)]

theorem junctionSolveSW_def (lamL lamR : ℝ) (uLMinus uRPlus : Fin 2 → ℝ) :
    junctionSolveSW lamL lamR uLMinus uRPlus =
      let a := uLMinus 0 + uLMinus 1 / lamL
      let b := uRPlus 0 - uRPlus 1 / lamR
      ![(lamL * a + lamR * b) / (lamL + lamR),
        (lamL * lamR * (a - b)) / (lamL + lamR)] := by rfl

@[simp, grind =]
theorem junctionSolveSW_zero (lamL lamR : ℝ) (uLMinus uRPlus : Fin 2 → ℝ) :
    junctionSolveSW lamL lamR uLMinus uRPlus 0 =
      (lamL * (uLMinus 0 + uLMinus 1 / lamL) + lamR * (uRPlus 0 - uRPlus 1 / lamR)) /
        (lamL + lamR) := by rfl

@[simp, grind =]
theorem junctionSolveSW_one (lamL lamR : ℝ) (uLMinus uRPlus : Fin 2 → ℝ) :
    junctionSolveSW lamL lamR uLMinus uRPlus 1 =
      (lamL * lamR * ((uLMinus 0 + uLMinus 1 / lamL) - (uRPlus 0 - uRPlus 1 / lamR))) /
        (lamL + lamR) := by rfl

/-- `junctionSolveSW` satisfies both `Φ_ℓ = 0` and `Φ_r = 0` whenever `λL ≠ 0`, `λR ≠ 0`,
and `λL + λR ≠ 0`. -/
theorem junctionSolveSW_spec {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0)
    (hLR : lamL + lamR ≠ 0) (uLMinus uRPlus : Fin 2 → ℝ) :
    let uStar := junctionSolveSW lamL lamR uLMinus uRPlus
    phiL lamL uLMinus uStar = 0 ∧ phiR lamR uRPlus uStar = 0 := by
  intro uStar
  simp only [phiL_def, phiR_def, uStar, junctionSolveSW_zero, junctionSolveSW_one]
  constructor <;> · field_simp; ring

/-- Uniqueness of the 2-canal relaxation junction state `u^*`. -/
theorem junctionSolveSW_unique {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0)
    (hLR : lamL + lamR ≠ 0) (uLMinus uRPlus uLStar uRStar : Fin 2 → ℝ)
    (hq : uLStar 1 = uRStar 1) (hh : uLStar 0 = uRStar 0)
    (hPhiL : phiL lamL uLMinus uLStar = 0) (hPhiR : phiR lamR uRPlus uRStar = 0) :
    uLStar = junctionSolveSW lamL lamR uLMinus uRPlus ∧
      uRStar = junctionSolveSW lamL lamR uLMinus uRPlus := by
  rw [phiL_def] at hPhiL
  rw [phiR_def] at hPhiR
  have h1 : lamL * uLStar 0 + uLStar 1 = lamL * uLMinus 0 + uLMinus 1 := by
    have := congrArg (lamL * ·) hPhiL
    field_simp [hL] at this
    linarith
  have h2 : lamR * uLStar 0 - uLStar 1 = lamR * uRPlus 0 - uRPlus 1 := by
    have := congrArg (lamR * ·) hPhiR
    rw [← hh, ← hq] at this
    field_simp [hR] at this
    linarith
  have huL : uLStar = junctionSolveSW lamL lamR uLMinus uRPlus := by
    ext i; revert i; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [junctionSolveSW_zero]
      field_simp [hL, hR, hLR]
      linear_combination h1 + h2
    · rw [junctionSolveSW_one]
      field_simp [hL, hR, hLR]
      linear_combination lamR * h1 - lamL * h2
  have huR : uRStar = uLStar := by
    ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨hh.symm, hq.symm⟩
  exact ⟨huL, huR.trans huL⟩

/-- Nonnegativity of the junction height `h^*` whenever left and right states satisfy
`0 ≤ h_ℓ^- + q_ℓ^- / λ_ℓ` and `0 ≤ h_r^+ - q_r^+ / λ_r`. -/
theorem junctionSolveSW_zero_nonneg {lamL lamR : ℝ} (hL : 0 < lamL) (hR : 0 < lamR)
    {uLMinus uRPlus : Fin 2 → ℝ} (ha : 0 ≤ uLMinus 0 + uLMinus 1 / lamL)
    (hb : 0 ≤ uRPlus 0 - uRPlus 1 / lamR) :
    0 ≤ junctionSolveSW lamL lamR uLMinus uRPlus 0 := by
  rw [junctionSolveSW_zero]
  exact div_nonneg (add_nonneg (mul_nonneg hL.le ha) (mul_nonneg hR.le hb)) (by linarith)

/-- Exact mass-flux conservation at the 2-canal junction for the Lax–Friedrichs scheme:
both the incoming and outgoing interface mass fluxes equal `q^*`. -/
theorem junctionSolveSW_massFlux_eq {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (uLMinus uRPlus uLStar uRStar : Fin 2 → ℝ)
    (hPhiL : phiL lamL uLMinus uLStar = 0) (hPhiR : phiR lamR uRPlus uRStar = 0) :
    laxFriedrichsFlux F lamL uLMinus uLStar 0 = uLStar 1 ∧
      laxFriedrichsFlux F lamR uRStar uRPlus 0 = uRStar 1 := by
  rw [phiL_def] at hPhiL
  rw [phiR_def] at hPhiR
  constructor
  · simp only [laxFriedrichsFlux_def, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hF]
    have hmul : lamL * (uLStar 0 - uLMinus 0) = uLMinus 1 - uLStar 1 := by
      have := congrArg (lamL * ·) hPhiL
      field_simp [hL] at this
      linarith
    rw [hmul]; ring
  · simp only [laxFriedrichsFlux_def, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hF]
    have hmul : lamR * (uRPlus 0 - uRStar 0) = uRPlus 1 - uRStar 1 := by
      have := congrArg (lamR * ·) hPhiR
      field_simp [hR] at this
      linarith
    rw [hmul]; ring

/-- Counterexample showing that a `+ q_r^* / λ_r` sign in the outgoing compatibility equation
makes the 2-canal system unsolvable when `λ_ℓ = λ_r = 1` and `h_ℓ^- + q_ℓ^- ≠ h_r^+ - q_r^+`. -/
theorem counterexample_wrong_phiR_sign :
    ¬ ∃ (hStar qStar : ℝ),
      (hStar + qStar / 1) - (1 + 0 / 1) = 0 ∧
      (hStar + qStar / 1) - (2 - 0 / 1) = 0 := by
  rintro ⟨hStar, qStar, h1, h2⟩
  linarith

/-- Incoming-canal momentum-component Maxwellian compatibility residual
`(q_ℓ^* + F(u_ℓ^*)₁ / λ_ℓ) - (q_ℓ^- + F(u_ℓ^-)₁ / λ_ℓ)`. -/
def phiLMom (g lamL : ℝ) (uLMinus uLStar : Fin 2 → ℝ) : ℝ :=
  (uLStar 1 + swFlux g uLStar 1 / lamL) - (uLMinus 1 + swFlux g uLMinus 1 / lamL)

/-- Outgoing-canal momentum-component Maxwellian compatibility residual
`(q_r^* - F(u_r^*)₁ / λ_r) - (q_r^+ - F(u_r^+)₁ / λ_r)`. -/
def phiRMom (g lamR : ℝ) (uRPlus uRStar : Fin 2 → ℝ) : ℝ :=
  (uRStar 1 - swFlux g uRStar 1 / lamR) - (uRPlus 1 - swFlux g uRPlus 1 / lamR)

theorem phiLMom_def (g lamL : ℝ) (uLMinus uLStar : Fin 2 → ℝ) :
    phiLMom g lamL uLMinus uLStar =
      (uLStar 1 + swFlux g uLStar 1 / lamL) - (uLMinus 1 + swFlux g uLMinus 1 / lamL) := by rfl

theorem phiRMom_def (g lamR : ℝ) (uRPlus uRStar : Fin 2 → ℝ) :
    phiRMom g lamR uRPlus uRStar =
      (uRStar 1 - swFlux g uRStar 1 / lamR) - (uRPlus 1 - swFlux g uRPlus 1 / lamR) := by rfl

/-- `phiLMom = 0` is equivalent to equality of the second components of `M₂`. -/
theorem phiLMom_eq_zero_iff_maxwellian2 (g : ℝ) {lamL : ℝ} (hlam : lamL ≠ 0)
    (uLMinus uLStar : Fin 2 → ℝ) :
    phiLMom g lamL uLMinus uLStar = 0 ↔
      maxwellian2 (swFlux g) (-lamL) lamL uLStar 1 =
        maxwellian2 (swFlux g) (-lamL) lamL uLMinus 1 := by
  rw [phiLMom_def, maxwellian2_symm (swFlux g) hlam, maxwellian2_symm (swFlux g) hlam]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, inv_mul_eq_div]
  constructor <;> intro h <;> linarith

/-- `phiRMom = 0` is equivalent to equality of the second components of `M₁`. -/
theorem phiRMom_eq_zero_iff_maxwellian1 (g : ℝ) {lamR : ℝ} (hlam : lamR ≠ 0)
    (uRPlus uRStar : Fin 2 → ℝ) :
    phiRMom g lamR uRPlus uRStar = 0 ↔
      maxwellian1 (swFlux g) (-lamR) lamR uRStar 1 =
        maxwellian1 (swFlux g) (-lamR) lamR uRPlus 1 := by
  rw [phiRMom_def, maxwellian1_symm (swFlux g) hlam, maxwellian1_symm (swFlux g) hlam]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inv_mul_eq_div]
  constructor <;> intro h <;> linarith

/-- Counterexample showing that the literal momentum-component Maxwellian equations in
`main_Tenna.tex:575-578` fail to match `(M₂)_1` (missing square in `q² / h` and missing `g`) and
`(M₁)_1` (wrong `+` sign on the outgoing side). -/
theorem counterexample_phiMom_paper_form :
    let g := (1 : ℝ)
    let lam := (4 : ℝ)
    let uL : Fin 2 → ℝ := ![4, 2]
    let uR : Fin 2 → ℝ := ![4, 2]
    0 < g ∧ 0 < uL 0 ∧ 0 < uR 0 ∧
      IsSubcriticalSW g (uL 0) (swVel uL) ∧
      IsSubcriticalSW g (uR 0) (swVel uR) ∧
      (|swVel uL| + Real.sqrt (g * uL 0) < lam) ∧
      (|swVel uR| + Real.sqrt (g * uR 0) < lam) ∧
      ((1 / 2 : ℝ) * (uL 1 + (uL 1 / uR 0 + (1 / 2 : ℝ) * uL 0 ^ 2) / lam) ≠
        maxwellian2 (swFlux g) (-lam) lam uL 1) ∧
      ((1 / 2 : ℝ) * (uR 1 + (uR 1 / uR 0 + (1 / 2 : ℝ) * uR 0 ^ 2) / lam) ≠
        maxwellian1 (swFlux g) (-lam) lam uR 1) := by
  intro g lam uL uR
  have hsub : IsSubcriticalSW g (uL 0) (swVel uL) := by
    simp only [isSubcriticalSW_iff, swVel_def, uL, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hws : |swVel uL| + Real.sqrt (g * uL 0) < lam := by
    simp only [swVel_def, uL, g, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num [uL], by norm_num [uR], hsub, hsub, hws, hws, ?_, ?_⟩
  · rw [maxwellian2_symm (swFlux g) (by norm_num [lam])]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      swFlux_one, uL, uR, g, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [maxwellian1_symm (swFlux g) (by norm_num [lam])]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      swFlux_one, uR, g, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end NetworkJunction

/-! ### 3. Well-Balanced Hydrostatic Reconstructions (Section 4.3) -/

section WellBalanced

/-- Audusse–Perthame reconstructed left and right interface states `(u_{i+1/2,-}, u_{i+1/2,+})`
reusing `hydrostaticDepthLeft` and `hydrostaticDepthRight`. -/
def reconstructSWStates (zL zR : ℝ) (uL uR : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let hL := hydrostaticDepthLeft zL zR (uL 0)
  let hR := hydrostaticDepthRight zL zR (uR 0)
  (![hL, if uL 0 = 0 then 0 else hL * (uL 1 / uL 0)],
   ![hR, if uR 0 = 0 then 0 else hR * (uR 1 / uR 0)])

theorem reconstructSWStates_def (zL zR : ℝ) (uL uR : Fin 2 → ℝ) :
    reconstructSWStates zL zR uL uR =
      let hL := hydrostaticDepthLeft zL zR (uL 0)
      let hR := hydrostaticDepthRight zL zR (uR 0)
      (![hL, if uL 0 = 0 then 0 else hL * (uL 1 / uL 0)],
       ![hR, if uR 0 = 0 then 0 else hR * (uR 1 / uR 0)]) := by rfl

@[simp, grind =]
theorem reconstructSWStates_fst_zero (zL zR : ℝ) (uL uR : Fin 2 → ℝ) :
    (reconstructSWStates zL zR uL uR).1 0 = hydrostaticDepthLeft zL zR (uL 0) := by rfl

@[simp, grind =]
theorem reconstructSWStates_fst_one (zL zR : ℝ) (uL uR : Fin 2 → ℝ) :
    (reconstructSWStates zL zR uL uR).1 1 =
      if uL 0 = 0 then 0 else hydrostaticDepthLeft zL zR (uL 0) * (uL 1 / uL 0) := by rfl

@[simp, grind =]
theorem reconstructSWStates_snd_zero (zL zR : ℝ) (uL uR : Fin 2 → ℝ) :
    (reconstructSWStates zL zR uL uR).2 0 = hydrostaticDepthRight zL zR (uR 0) := by rfl

@[simp, grind =]
theorem reconstructSWStates_snd_one (zL zR : ℝ) (uL uR : Fin 2 → ℝ) :
    (reconstructSWStates zL zR uL uR).2 1 =
      if uR 0 = 0 then 0 else hydrostaticDepthRight zL zR (uR 0) * (uR 1 / uR 0) := by rfl

/-- Lake-at-rest symmetry of `reconstructSWStates`: at `h_L + z_L = h_R + z_R` and
`q_L = q_R = 0`, both reconstructed interface states coincide identically. -/
theorem reconstructSWStates_lake_at_rest {zL zR : ℝ} {uL uR : Fin 2 → ℝ}
    (hw : uL 0 + zL = uR 0 + zR) (hqL : uL 1 = 0) (hqR : uR 1 = 0) :
    (reconstructSWStates zL zR uL uR).1 = (reconstructSWStates zL zR uL uR).2 := by
  ext i; revert i; rw [Fin.forall_fin_two]
  refine ⟨hydrostaticDepth_lake_at_rest hw, ?_⟩
  simp [reconstructSWStates, hqL, hqR]

/-- Audusse–Perthame centered cell topographic source vector
`![0, hydrostaticCellSource g zL zM zR hM]`. -/
def swWellBalancedSource (g zL zM zR hM : ℝ) : Fin 2 → ℝ :=
  ![0, hydrostaticCellSource g zL zM zR hM]

theorem swWellBalancedSource_def (g zL zM zR hM : ℝ) :
    swWellBalancedSource g zL zM zR hM = ![0, hydrostaticCellSource g zL zM zR hM] := by rfl

@[simp, grind =]
theorem swWellBalancedSource_zero (g zL zM zR hM : ℝ) :
    swWellBalancedSource g zL zM zR hM 0 = 0 := by rfl

@[simp, grind =]
theorem swWellBalancedSource_one (g zL zM zR hM : ℝ) :
    swWellBalancedSource g zL zM zR hM 1 = hydrostaticCellSource g zL zM zR hM := by rfl

/-- Delestre–Lagrée reconstructed left interface radius `√(a_{i+1/2,-})`. -/
def bfHydrostaticRadiusLeft (aL a0L a0R : ℝ) : ℝ :=
  max (Real.sqrt aL + min (Real.sqrt a0R - Real.sqrt a0L) 0) 0

/-- Delestre–Lagrée reconstructed right interface radius `√(a_{i+1/2,+})`. -/
def bfHydrostaticRadiusRight (aR a0L a0R : ℝ) : ℝ :=
  max (Real.sqrt aR - max (Real.sqrt a0R - Real.sqrt a0L) 0) 0

/-- Reconstructed left interface arterial cross-section `a_{i+1/2,-}`. -/
def bfHydrostaticAreaLeft (aL a0L a0R : ℝ) : ℝ :=
  bfHydrostaticRadiusLeft aL a0L a0R ^ 2

/-- Reconstructed right interface arterial cross-section `a_{i+1/2,+}`. -/
def bfHydrostaticAreaRight (aR a0L a0R : ℝ) : ℝ :=
  bfHydrostaticRadiusRight aR a0L a0R ^ 2

theorem bfHydrostaticRadiusLeft_def (aL a0L a0R : ℝ) :
    bfHydrostaticRadiusLeft aL a0L a0R =
      max (Real.sqrt aL + min (Real.sqrt a0R - Real.sqrt a0L) 0) 0 := by rfl

theorem bfHydrostaticRadiusRight_def (aR a0L a0R : ℝ) :
    bfHydrostaticRadiusRight aR a0L a0R =
      max (Real.sqrt aR - max (Real.sqrt a0R - Real.sqrt a0L) 0) 0 := by rfl

theorem bfHydrostaticAreaLeft_def (aL a0L a0R : ℝ) :
    bfHydrostaticAreaLeft aL a0L a0R = bfHydrostaticRadiusLeft aL a0L a0R ^ 2 := by rfl

theorem bfHydrostaticAreaRight_def (aR a0L a0R : ℝ) :
    bfHydrostaticAreaRight aR a0L a0R = bfHydrostaticRadiusRight aR a0L a0R ^ 2 := by rfl

lemma bfHydrostaticRadiusLeft_nonneg (aL a0L a0R : ℝ) :
    0 ≤ bfHydrostaticRadiusLeft aL a0L a0R := le_max_right _ 0

lemma bfHydrostaticRadiusRight_nonneg (aR a0L a0R : ℝ) :
    0 ≤ bfHydrostaticRadiusRight aR a0L a0R := le_max_right _ 0

lemma bfHydrostaticAreaLeft_nonneg (aL a0L a0R : ℝ) :
    0 ≤ bfHydrostaticAreaLeft aL a0L a0R := sq_nonneg _

lemma bfHydrostaticAreaRight_nonneg (aR a0L a0R : ℝ) :
    0 ≤ bfHydrostaticAreaRight aR a0L a0R := sq_nonneg _

lemma bfHydrostaticAreaLeft_le {aL : ℝ} (ha : 0 ≤ aL) (a0L a0R : ℝ) :
    bfHydrostaticAreaLeft aL a0L a0R ≤ aL := by
  have hr0 : 0 ≤ bfHydrostaticRadiusLeft aL a0L a0R := le_max_right _ 0
  have hrle : bfHydrostaticRadiusLeft aL a0L a0R ≤ Real.sqrt aL :=
    max_le (by linarith [min_le_right (Real.sqrt a0R - Real.sqrt a0L) 0]) (Real.sqrt_nonneg aL)
  calc
    bfHydrostaticAreaLeft aL a0L a0R = bfHydrostaticRadiusLeft aL a0L a0R ^ 2 := by rfl
    _ ≤ Real.sqrt aL ^ 2 := sq_le_sq' (by linarith) hrle
    _ = aL := Real.sq_sqrt ha

lemma bfHydrostaticAreaRight_le {aR : ℝ} (ha : 0 ≤ aR) (a0L a0R : ℝ) :
    bfHydrostaticAreaRight aR a0L a0R ≤ aR := by
  have hr0 : 0 ≤ bfHydrostaticRadiusRight aR a0L a0R := le_max_right _ 0
  have hrle : bfHydrostaticRadiusRight aR a0L a0R ≤ Real.sqrt aR :=
    max_le (by linarith [le_max_right (Real.sqrt a0R - Real.sqrt a0L) 0]) (Real.sqrt_nonneg aR)
  calc
    bfHydrostaticAreaRight aR a0L a0R = bfHydrostaticRadiusRight aR a0L a0R ^ 2 := by rfl
    _ ≤ Real.sqrt aR ^ 2 := sq_le_sq' (by linarith) hrle
    _ = aR := Real.sq_sqrt ha

/-- Eternal-rest symmetry: whenever `√a_L - √a_{0,L} = √a_R - √a_{0,R}`, the left and right
Delestre–Lagrée reconstructed radii agree identically. -/
theorem bfHydrostaticRadius_eternal_rest {aL aR a0L a0R : ℝ}
    (h : Real.sqrt aL - Real.sqrt a0L = Real.sqrt aR - Real.sqrt a0R) :
    bfHydrostaticRadiusLeft aL a0L a0R = bfHydrostaticRadiusRight aR a0L a0R := by
  rw [bfHydrostaticRadiusLeft_def, bfHydrostaticRadiusRight_def]
  congr 1
  rcases le_total (Real.sqrt a0L) (Real.sqrt a0R) with hle | hge
  · rw [min_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
    linarith
  · rw [min_eq_left (sub_nonpos.mpr hge), max_eq_right (sub_nonpos.mpr hge)]
    linarith

/-- Eternal-rest symmetry of Delestre–Lagrée reconstructed cross-sectional areas. -/
theorem bfHydrostaticArea_eternal_rest {aL aR a0L a0R : ℝ}
    (h : Real.sqrt aL - Real.sqrt a0L = Real.sqrt aR - Real.sqrt a0R) :
    bfHydrostaticAreaLeft aL a0L a0R = bfHydrostaticAreaRight aR a0L a0R := by
  rw [bfHydrostaticAreaLeft_def, bfHydrostaticAreaRight_def, bfHydrostaticRadius_eternal_rest h]

/-- Delestre–Lagrée arterial flux with constant stiffness `β`:
`F(a, q) = (q, α q² / a + (β / (3 ρ)) a^{3/2})ᵀ`. -/
def bfDelestreFlux (α β ρ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, α * u 1 ^ 2 / u 0 + (β / (3 * ρ)) * (u 0 * Real.sqrt (u 0))]

theorem bfDelestreFlux_def (α β ρ : ℝ) (u : Fin 2 → ℝ) :
    bfDelestreFlux α β ρ u =
      ![u 1, α * u 1 ^ 2 / u 0 + (β / (3 * ρ)) * (u 0 * Real.sqrt (u 0))] := by rfl

@[simp, grind =]
theorem bfDelestreFlux_zero (α β ρ : ℝ) (u : Fin 2 → ℝ) : bfDelestreFlux α β ρ u 0 = u 1 := by rfl

@[simp, grind =]
theorem bfDelestreFlux_one (α β ρ : ℝ) (u : Fin 2 → ℝ) :
    bfDelestreFlux α β ρ u 1 =
      α * u 1 ^ 2 / u 0 + (β / (3 * ρ)) * (u 0 * Real.sqrt (u 0)) := by rfl

/-- Delestre–Lagrée reconstructed state pair at an arterial interface. -/
def reconstructBFStates (a0L a0R : ℝ) (uL uR : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let aL := bfHydrostaticAreaLeft (uL 0) a0L a0R
  let aR := bfHydrostaticAreaRight (uR 0) a0L a0R
  (![aL, if uL 0 = 0 then 0 else aL * (uL 1 / uL 0)],
   ![aR, if uR 0 = 0 then 0 else aR * (uR 1 / uR 0)])

theorem reconstructBFStates_def (a0L a0R : ℝ) (uL uR : Fin 2 → ℝ) :
    reconstructBFStates a0L a0R uL uR =
      let aL := bfHydrostaticAreaLeft (uL 0) a0L a0R
      let aR := bfHydrostaticAreaRight (uR 0) a0L a0R
      (![aL, if uL 0 = 0 then 0 else aL * (uL 1 / uL 0)],
       ![aR, if uR 0 = 0 then 0 else aR * (uR 1 / uR 0)]) := by rfl

@[simp, grind =]
theorem reconstructBFStates_fst_zero (a0L a0R : ℝ) (uL uR : Fin 2 → ℝ) :
    (reconstructBFStates a0L a0R uL uR).1 0 = bfHydrostaticAreaLeft (uL 0) a0L a0R := by rfl

@[simp, grind =]
theorem reconstructBFStates_fst_one (a0L a0R : ℝ) (uL uR : Fin 2 → ℝ) :
    (reconstructBFStates a0L a0R uL uR).1 1 =
      if uL 0 = 0 then 0 else bfHydrostaticAreaLeft (uL 0) a0L a0R * (uL 1 / uL 0) := by rfl

@[simp, grind =]
theorem reconstructBFStates_snd_zero (a0L a0R : ℝ) (uL uR : Fin 2 → ℝ) :
    (reconstructBFStates a0L a0R uL uR).2 0 = bfHydrostaticAreaRight (uR 0) a0L a0R := by rfl

@[simp, grind =]
theorem reconstructBFStates_snd_one (a0L a0R : ℝ) (uL uR : Fin 2 → ℝ) :
    (reconstructBFStates a0L a0R uL uR).2 1 =
      if uR 0 = 0 then 0 else bfHydrostaticAreaRight (uR 0) a0L a0R * (uR 1 / uR 0) := by rfl

/-- Eternal-rest symmetry of `reconstructBFStates`: when `√a_L - √a_{0,L} = √a_R - √a_{0,R}`
and `q_L = q_R = 0`, both reconstructed arterial interface states agree identically. -/
theorem reconstructBFStates_eternal_rest {a0L a0R : ℝ} {uL uR : Fin 2 → ℝ}
    (hw : Real.sqrt (uL 0) - Real.sqrt a0L = Real.sqrt (uR 0) - Real.sqrt a0R)
    (hqL : uL 1 = 0) (hqR : uR 1 = 0) :
    (reconstructBFStates a0L a0R uL uR).1 = (reconstructBFStates a0L a0R uL uR).2 := by
  ext i; revert i; rw [Fin.forall_fin_two]
  refine ⟨bfHydrostaticArea_eternal_rest hw, ?_⟩
  simp [reconstructBFStates_def, hqL, hqR]

/-- Delestre–Lagrée centered cell topographic source
`S_i = (0, (β / (3 ρ)) ((a_{i+1/2,-})^{3/2} - (a_{i-1/2,+})^{3/2}))ᵀ`. -/
def bfWellBalancedSource (β ρ a0L a0M a0R aM : ℝ) : Fin 2 → ℝ :=
  ![0, (β / (3 * ρ)) *
    (bfHydrostaticRadiusLeft aM a0M a0R ^ 3 - bfHydrostaticRadiusRight aM a0L a0M ^ 3)]

theorem bfWellBalancedSource_def (β ρ a0L a0M a0R aM : ℝ) :
    bfWellBalancedSource β ρ a0L a0M a0R aM =
      ![0, (β / (3 * ρ)) *
        (bfHydrostaticRadiusLeft aM a0M a0R ^ 3 -
          bfHydrostaticRadiusRight aM a0L a0M ^ 3)] := by
  rfl

@[simp, grind =]
theorem bfWellBalancedSource_zero (β ρ a0L a0M a0R aM : ℝ) :
    bfWellBalancedSource β ρ a0L a0M a0R aM 0 = 0 := by rfl

@[simp, grind =]
theorem bfWellBalancedSource_one (β ρ a0L a0M a0R aM : ℝ) :
    bfWellBalancedSource β ρ a0L a0M a0R aM 1 =
      (β / (3 * ρ)) *
        (bfHydrostaticRadiusLeft aM a0M a0R ^ 3 -
          bfHydrostaticRadiusRight aM a0L a0M ^ 3) := by
  rfl

end WellBalanced

end Papers.arxiv_2512_02989
