/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugur G. Abdulla, Jose H. Rodrigues, "Cancer
   Detection via Electrical Impedance Tomography and Optimal Control of Elliptic PDEs",
   arXiv:2509.02050, https://arxiv.org/abs/2509.02050. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02050.FrechetDifferentiability

/-!
# Source Discrepancy Witnesses for `arXiv:2509.02050`

Formalizes compiling counterexample witnesses on genuine Complete Electrode Model carriers for two
mathematical discrepancies in `main.tex`:

1. **Omitted conductivity factor `σ(x)` in `\eqref{bc_3}` (`main.tex` line 87)**:
   `\eqref{bc_2}` states `u + Z_l σ(x) ∂u/∂ν = U_l` on `E_l`, so the physical current flux is
   `∫_{E_l} σ(x) ∂u/∂ν ds = ∫_{E_l} (U_l - u) / Z_l ds = I_l`, whereas `\eqref{bc_3}` writes
   `∫_{E_l} ∂u/∂ν ds = I_l` without `σ(x)`. For constant `σ ≡ 2`, the unscaled flux
   `(1 / 2) * elecCurrentFlux D U u l` differs from `I_l` whenever `I_l ≠ 0`.
2. **Step 6 voltage update (`main.tex` lines 236–238)**:
   Line 236 writes `U^{N+1}_k = U^{N+1}_k - ...` (referencing `U^{N+1}_k` instead of `U^N_k`),
   and line 238 omits `- I^j_l` inside the bracket compared to the Fréchet gradient
   `\eqref{grad_U}` (line 184). At an exact optimal solution `U = U_star` attaining
   `elecCurrentFlux D (rotVec j U) (u j) = I j`, `frechetGradU` vanishes whereas the bracket in
   line 238 evaluates to `∑ j, ∑ l, 2 * I j l * elecCurrentFlux D (e_{θ_{kj}}) (w^{θ_{kj}}) l`,
   which is strictly positive for `m = 2` and `U = (1, -1)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2509_02050

/-! ### 1. Omitted Conductivity Factor `σ(x)` in `\eqref{bc_3}` (`main.tex` line 87) -/

section BoundaryFluxErratum

/-- Pointwise lower bound `2 ≤ σ x` a.e. from `σ =ᵐ 2`. -/
theorem ae_two_le_of_ae_eq_two {n m : ℕ} (D : ElectrodeDomain n m)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    (hσ : σ =ᵐ[volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ (2 : ℝ)) :
    ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), (2 : ℝ) ≤ σ x := by
  filter_upwards [hσ] with x hx
  rw [hx]

/-- **Erratum 1 (`main.tex` line 87, `\eqref{bc_3}`)**: for any CEM domain `D : ElectrodeDomain n m`
with constant conductivity `σ = 2` (`μ = 2`) and any voltage `U` whose true electrode current flux
`I = elecCurrentFlux D U (cemForwardSol D hμ hσ U)` satisfies `I l ≠ 0`, the unscaled normal-flux
integral `(1 / 2) * elecCurrentFlux D U (cemForwardSol D hμ hσ U) l` differs from `I l`. -/
theorem errata_missing_conductivity_in_bc3 {n m : ℕ} (D : ElectrodeDomain n m)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    (hσ : σ =ᵐ[volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ (2 : ℝ))
    {U I : EuclideanSpace ℝ (Fin m)}
    (hI : elecCurrentFlux D U
      (cemForwardSol D (by norm_num : (0 : ℝ) < 2) (ae_two_le_of_ae_eq_two D hσ) U) = I)
    {l : Fin m} (hl : I l ≠ 0) :
    (1 / 2 : ℝ) * elecCurrentFlux D U
      (cemForwardSol D (by norm_num : (0 : ℝ) < 2) (ae_two_le_of_ae_eq_two D hσ) U) l ≠ I l := by
  have hflux_l : elecCurrentFlux D U
      (cemForwardSol D (by norm_num : (0 : ℝ) < 2) (ae_two_le_of_ae_eq_two D hσ) U) l = I l :=
    congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x l) hI
  rw [hflux_l]
  intro heq
  apply hl
  linarith

/-- Non-vacuity witness for Erratum 1: on any 2-electrode CEM domain `D : ElectrodeDomain n 2`
with constant conductivity `σ = 2` and grounded voltage `U = (1, -1)`, there exists an electrode
`l : Fin 2` at which the unscaled flux `(1 / 2) * elecCurrentFlux ... l` differs from the true
current flux `elecCurrentFlux ... l`. -/
theorem exists_errata_missing_conductivity_in_bc3 {n : ℕ} (D : ElectrodeDomain n 2)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    (hσ : σ =ᵐ[volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ (2 : ℝ)) :
    let U : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
    let u := cemForwardSol D (by norm_num : (0 : ℝ) < 2) (ae_two_le_of_ae_eq_two D hσ) U
    ∃ l : Fin 2, (1 / 2 : ℝ) * elecCurrentFlux D U u l ≠ elecCurrentFlux D U u l := by
  intro U u
  have hU_mem : U ∈ groundedSubspace 2 := by
    rw [mem_groundedSubspace_iff, Fin.sum_univ_two]
    simp [U]
  have hU_ne : U ≠ 0 := by
    intro h
    have h0 : U 0 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [U] at h0
  have hflux_ne : elecCurrentFlux D U u ≠ 0 := fun h0 ↦
    hU_ne (eq_zero_of_mem_groundedSubspace_of_elecCurrentFlux_eq_zero D
      (by norm_num : (0 : ℝ) < 2) (ae_two_le_of_ae_eq_two D hσ) hU_mem h0)
  have hex : ∃ l : Fin 2, elecCurrentFlux D U u l ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hflux_ne
    ext l
    exact hall l
  obtain ⟨l, hl⟩ := hex
  exact ⟨l, errata_missing_conductivity_in_bc3 D hσ rfl hl⟩

end BoundaryFluxErratum

/-! ### 2. Step 6 Voltage Update Gradient Discrepancy (`main.tex` lines 236–238) -/

section Step6VoltageErratum

/-- Gradient bracket written in Step 6 (`main.tex` line 238), which omits the target current term
`- I^j_l` inside the first factor compared to `frechetGradU`. -/
def step6UpdateBracket {n m : ℕ} (D : ElectrodeDomain n m)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U_star : EuclideanSpace ℝ (Fin m)) (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm fun k ↦
    (∑ j : Fin m, ∑ l : Fin m,
      2 * elecCurrentFlux D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) l *
        elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1)
          (cemForwardSol D hμ hσ (EuclideanSpace.single (rotIndex k j) 1)) l) +
    2 * β * (U k - U_star k)

/-- Definitional unfolding of `step6UpdateBracket`. -/
theorem step6UpdateBracket_def {n m : ℕ} (D : ElectrodeDomain n m)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U_star : EuclideanSpace ℝ (Fin m)) (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) :
    step6UpdateBracket D hμ hσ U_star β U =
      (EuclideanSpace.equiv (Fin m) ℝ).symm fun k ↦
        (∑ j : Fin m, ∑ l : Fin m,
          2 * elecCurrentFlux D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) l *
            elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1)
              (cemForwardSol D hμ hσ (EuclideanSpace.single (rotIndex k j) 1)) l) +
        2 * β * (U k - U_star k) := by rfl

/-- Coordinate evaluation of `step6UpdateBracket`. -/
@[simp, grind =]
theorem step6UpdateBracket_apply {n m : ℕ} (D : ElectrodeDomain n m)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U_star : EuclideanSpace ℝ (Fin m)) (β : ℝ) (U : EuclideanSpace ℝ (Fin m))
    (k : Fin m) :
    step6UpdateBracket D hμ hσ U_star β U k =
      (∑ j : Fin m, ∑ l : Fin m,
        2 * elecCurrentFlux D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) l *
          elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1)
            (cemForwardSol D hμ hσ (EuclideanSpace.single (rotIndex k j) 1)) l) +
      2 * β * (U k - U_star k) := by rfl

/-- At an exact optimal control `(σ, U_star)` attaining `elecCurrentFlux D (rotVec j U) (u j) = I j`
for all `j`, the true Fréchet gradient `frechetGradU` (`\eqref{grad_U}`) vanishes. -/
theorem frechetGradU_eq_zero_of_flux_eq {n m : ℕ} (D : ElectrodeDomain n m)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {U U_star : EuclideanSpace ℝ (Fin m)} {I_mat : Fin m → EuclideanSpace ℝ (Fin m)}
    (hflux : ∀ j : Fin m,
      elecCurrentFlux D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) = I_mat j)
    (hU : U = U_star) (β : ℝ) :
    frechetGradU D hμ hσ I_mat U_star β U = 0 := by
  ext k
  rw [frechetGradU_apply, hU, sub_self, mul_zero, add_zero, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hjl : elecCurrentFlux D (rotVec j U_star)
      (cemForwardSol D hμ hσ (rotVec j U_star)) l = I_mat j l :=
    congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x l) (hU ▸ hflux j)
  rw [hjl, sub_self, mul_zero, zero_mul]

/-- **Erratum 2 (`main.tex` lines 236–238)**: when `elecCurrentFlux D (rotVec j U) (u j) = I j`
for all `j` and `U = U_star`, the true Fréchet gradient `frechetGradU` is `0`, whereas
`step6UpdateBracket` evaluates to
`∑ j, ∑ l, 2 * I j l * elecCurrentFlux D (e_{θ_{kj}}) (w^{θ_{kj}}) l`. -/
theorem errata_step6_voltage_gradient_discrepancy {n m : ℕ} (D : ElectrodeDomain n m)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {U U_star : EuclideanSpace ℝ (Fin m)} {I_mat : Fin m → EuclideanSpace ℝ (Fin m)}
    (hflux : ∀ j : Fin m,
      elecCurrentFlux D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) = I_mat j)
    (hU : U = U_star) (β : ℝ) (k : Fin m) :
    step6UpdateBracket D hμ hσ U_star β U k =
      ∑ j : Fin m, ∑ l : Fin m,
        2 * I_mat j l *
          elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1)
            (cemForwardSol D hμ hσ (EuclideanSpace.single (rotIndex k j) 1)) l := by
  rw [step6UpdateBracket_apply, hU, sub_self, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hjl : elecCurrentFlux D (rotVec j U_star)
      (cemForwardSol D hμ hσ (rotVec j U_star)) l = I_mat j l :=
    congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x l) (hU ▸ hflux j)
  rw [hjl]

private lemma cemForwardSol_basis_two_sum_eq_constW1p {n : ℕ} (D : ElectrodeDomain n 2)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x) :
    cemForwardSol D hμ hσ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) =
      D.constW1p 1 := by
  refine (eq_cemForwardSol_of_forall D hμ hσ fun η ↦ ?_).symm
  rw [cemBilinForm_apply_split, cemGradFormCLM_constW1p_left, zero_add,
    elecRobinFormL_symm, elecRobinFormL_constW1p_one_right, forwardRhsL_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl :
      ((EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2))) l = 1 := by
    fin_cases l <;> simp
  rw [hl, div_eq_mul_inv, one_mul, mul_comm]

private lemma sum_elecCurrentFlux_basis_two_eq_zero {n : ℕ} (D : ElectrodeDomain n 2)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x) :
    elecCurrentFlux D (EuclideanSpace.single 0 1)
        (cemForwardSol D hμ hσ (EuclideanSpace.single 0 1)) +
      elecCurrentFlux D (EuclideanSpace.single 1 1)
        (cemForwardSol D hμ hσ (EuclideanSpace.single 1 1)) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hlin_sol : cemForwardSol D hμ hσ e₀ + cemForwardSol D hμ hσ e₁ = D.constW1p 1 :=
    ((congrArg₂ (· + ·) (cemForwardSolCLM_apply D hμ hσ e₀).symm
      (cemForwardSolCLM_apply D hμ hσ e₁).symm).trans
      (((cemForwardSolCLM D hμ hσ).map_add e₀ e₁).symm.trans
        (cemForwardSolCLM_apply D hμ hσ (e₀ + e₁)))).trans
      (cemForwardSol_basis_two_sum_eq_constW1p D hμ hσ)
  ext l
  rw [PiLp.add_apply, PiLp.zero_apply]
  have h0 := elecCurrentFlux_apply D e₀ (cemForwardSol D hμ hσ e₀) l
  have h1 := elecCurrentFlux_apply D e₁ (cemForwardSol D hμ hσ e₁) l
  have hint_sum :
      elecIntegralL D l (cemForwardSol D hμ hσ e₀) +
        elecIntegralL D l (cemForwardSol D hμ hσ e₁) =
      (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (D.electrodes l)).toReal :=
    ((elecIntegralL D l).map_add _ _).symm.trans
      ((congrArg (elecIntegralL D l) hlin_sol).trans
        ((elecIntegralL_constW1p D l 1).trans (mul_one _)))
  have he_sum : e₀ l + e₁ l = 1 := by fin_cases l <;> simp [e₀, e₁]
  rw [h0, h1]
  linear_combination (D.impedances l)⁻¹ *
    ((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      (D.electrodes l)).toReal * he_sum - hint_sum)

private lemma sub_elecCurrentFlux_basis_two {n : ℕ} (D : ElectrodeDomain n 2)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x) :
    elecCurrentFlux D (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)
        (cemForwardSol D hμ hσ (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)) =
      elecCurrentFlux D (EuclideanSpace.single 0 1)
          (cemForwardSol D hμ hσ (EuclideanSpace.single 0 1)) -
        elecCurrentFlux D (EuclideanSpace.single 1 1)
          (cemForwardSol D hμ hσ (EuclideanSpace.single 1 1)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hsub_sol : cemForwardSol D hμ hσ (e₀ - e₁) =
      cemForwardSol D hμ hσ e₀ - cemForwardSol D hμ hσ e₁ :=
    ((cemForwardSolCLM_apply D hμ hσ (e₀ - e₁)).symm.trans
      ((cemForwardSolCLM D hμ hσ).map_sub e₀ e₁)).trans
      (congrArg₂ (· - ·) (cemForwardSolCLM_apply D hμ hσ e₀)
        (cemForwardSolCLM_apply D hμ hσ e₁))
  ext l
  have hint_sub : elecIntegralL D l (cemForwardSol D hμ hσ (e₀ - e₁)) =
      elecIntegralL D l (cemForwardSol D hμ hσ e₀) -
        elecIntegralL D l (cemForwardSol D hμ hσ e₁) :=
    (congrArg (elecIntegralL D l) hsub_sol).trans ((elecIntegralL D l).map_sub _ _)
  rw [PiLp.sub_apply, elecCurrentFlux_apply, elecCurrentFlux_apply, elecCurrentFlux_apply,
    PiLp.sub_apply, hint_sub]
  ring

private lemma neg_elecCurrentFlux_basis_two {n : ℕ} (D : ElectrodeDomain n 2)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin 2)) :
    elecCurrentFlux D (-U) (cemForwardSol D hμ hσ (-U)) =
      -elecCurrentFlux D U (cemForwardSol D hμ hσ U) := by
  have hneg_sol : cemForwardSol D hμ hσ (-U) = -cemForwardSol D hμ hσ U :=
    ((cemForwardSolCLM_apply D hμ hσ (-U)).symm.trans
      ((cemForwardSolCLM D hμ hσ).map_neg U)).trans
      (congrArg Neg.neg (cemForwardSolCLM_apply D hμ hσ U))
  ext l
  have hint_neg : elecIntegralL D l (cemForwardSol D hμ hσ (-U)) =
      -elecIntegralL D l (cemForwardSol D hμ hσ U) :=
    (congrArg (elecIntegralL D l) hneg_sol).trans ((elecIntegralL D l).map_neg _)
  rw [PiLp.neg_apply, elecCurrentFlux_apply, elecCurrentFlux_apply, PiLp.neg_apply, hint_neg]
  ring

/-- Concrete 2-electrode witness for Erratum 2: on any `ElectrodeDomain n 2` with `σ ≥ μ > 0`
a.e., taking `U = U_star = (1, -1) ∈ groundedSubspace 2` and exact rotated currents `I^j`, the
true Fréchet gradient `frechetGradU` vanishes while `step6UpdateBracket ... 0 > 0`. -/
theorem exists_pos_step6UpdateBracket_of_two_electrodes {n : ℕ} (D : ElectrodeDomain n 2)
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x) (β : ℝ) :
    let U_star : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
    let I_mat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ elecCurrentFlux D (rotVec j U_star) (cemForwardSol D hμ hσ (rotVec j U_star))
    frechetGradU D hμ hσ I_mat U_star β U_star = 0 ∧
      0 < step6UpdateBracket D hμ hσ U_star β U_star 0 := by
  intro U_star I_mat
  refine ⟨frechetGradU_eq_zero_of_flux_eq D hμ hσ (fun _ ↦ rfl) rfl β, ?_⟩
  rw [errata_step6_voltage_gradient_discrepancy D hμ hσ (fun _ ↦ rfl) rfl β 0]
  let f₀ : EuclideanSpace ℝ (Fin 2) :=
    elecCurrentFlux D (EuclideanSpace.single 0 1)
      (cemForwardSol D hμ hσ (EuclideanSpace.single 0 1))
  let f₁ : EuclideanSpace ℝ (Fin 2) :=
    elecCurrentFlux D (EuclideanSpace.single 1 1)
      (cemForwardSol D hμ hσ (EuclideanSpace.single 1 1))
  have hf₁ : f₁ = -f₀ := eq_neg_of_add_eq_zero_right (sum_elecCurrentFlux_basis_two_eq_zero D hμ hσ)
  have hU_mem : U_star ∈ groundedSubspace 2 := by
    rw [mem_groundedSubspace_iff, Fin.sum_univ_two]
    simp [U_star]
  have hU_ne : U_star ≠ 0 := by
    intro h
    have h0 : U_star 0 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [U_star] at h0
  have hI0 : I_mat 0 = 2 • f₀ := by
    have hrot0 : rotVec 0 U_star = U_star := rotVec_zero U_star
    have hfluxU : elecCurrentFlux D U_star (cemForwardSol D hμ hσ U_star) = f₀ - f₁ :=
      sub_elecCurrentFlux_basis_two D hμ hσ
    simp only [I_mat, hrot0, hfluxU, hf₁, sub_neg_eq_add, two_smul]
  have hI1 : I_mat 1 = -(2 • f₀) := by
    have hrot1 : rotVec 1 U_star = -U_star := by
      ext l
      fin_cases l <;> simp [U_star]
    have hfluxU : elecCurrentFlux D U_star (cemForwardSol D hμ hσ U_star) = f₀ - f₁ :=
      sub_elecCurrentFlux_basis_two D hμ hσ
    simp only [I_mat, hrot1, neg_elecCurrentFlux_basis_two, hfluxU, hf₁, sub_neg_eq_add, two_smul]
  have hf₀_ne : f₀ ≠ 0 := by
    intro hf0
    have hrot0 : rotVec 0 U_star = U_star := rotVec_zero U_star
    have hfluxU : elecCurrentFlux D U_star (cemForwardSol D hμ hσ U_star) = 0 := by
      have h0 : I_mat 0 = 0 := by rw [hI0, hf0, smul_zero]
      simpa only [I_mat, hrot0] using h0
    exact hU_ne (eq_zero_of_mem_groundedSubspace_of_elecCurrentFlux_eq_zero D hμ hσ hU_mem hfluxU)
  have hsq_pos : 0 < f₀ 0 ^ 2 + f₀ 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : f₀ 0 = 0 := by nlinarith [sq_nonneg (f₀ 0), sq_nonneg (f₀ 1)]
    have h1 : f₀ 1 = 0 := by nlinarith [sq_nonneg (f₀ 0), sq_nonneg (f₀ 1)]
    apply hf₀_ne
    ext l
    fin_cases l <;> simp [h0, h1]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hθ00 : rotIndex (0 : Fin 2) 0 = 0 := (rotIndex_apply (0 : Fin 2) 0).trans rfl
  have hθ01 : rotIndex (0 : Fin 2) 1 = 1 := (rotIndex_apply (0 : Fin 2) 1).trans rfl
  simp only [hθ00, hθ01]
  change 2 * I_mat 0 0 * f₀ 0 + 2 * I_mat 0 1 * f₀ 1 +
      (2 * I_mat 1 0 * f₁ 0 + 2 * I_mat 1 1 * f₁ 1) > 0
  simp only [hI0, hI1, hf₁, PiLp.smul_apply, PiLp.neg_apply, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

end Step6VoltageErratum

end Papers.arxiv_2509_02050
