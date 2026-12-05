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

public import Papers.arxiv_2509_02050.OptimalControl

/-!
# Fréchet Differentiability of the CEM State Map and Problem `𝒦` (Theorem 1)

Formalizes the tangent forward state operator, Fréchet differentiability of the forward CEM
solution map `(σ, U) ↦ u(·; σ, U)`, the conductivity and voltage Fréchet gradient formulas
`\eqref{grad_A}` and `\eqref{grad_U}`, and Theorem 1 (Fréchet differentiability of `𝒦` on
`V_R`) from Section 2.2 of `arXiv:2509.02050` (`main.tex`).

## Main declarations

* `Papers.arxiv_2509_02050.tangentForwardSolCLM`,
  `Papers.arxiv_2509_02050.hasFDerivAt_cemForwardSol`: tangent forward state operator and Fréchet
  differentiability of `(σ, U) ↦ u(·; σ, U)`.
* `Papers.arxiv_2509_02050.frechetGradSigma`, `Papers.arxiv_2509_02050.frechetGradU`,
  `Papers.arxiv_2509_02050.costFunctionalKFDerivCLM`,
  `Papers.arxiv_2509_02050.hasFDerivAt_costFunctionalK`: Fréchet gradient formulas
  `\eqref{grad_A}`–`\eqref{grad_U}` and Theorem 1 (Fréchet differentiability of `𝒦`).

## Source correspondence

* `main.tex` lines 175–194; `frechetGradU` implements the exact
  formula from lines 184–186 (the Step 6 discrepancy at line 238 is documented in `README.md`
  Formalization Notes and `Errata.lean`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2509_02050

/-! ### 1. Tangent Forward State Map and Fréchet Differentiability of `cemForwardSol` -/

section TangentForwardState

variable {n m : ℕ} (D : ElectrodeDomain n m)

private def tangentForwardRhsCLM
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin m)) →L[ℝ]
      StrongDual ℝ (W1p volume D.domain 2) :=
  (forwardRhsL D).comp
      (ContinuousLinearMap.snd ℝ
        (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
        (EuclideanSpace ℝ (Fin m))) -
    ((cemGradFormCLM D).flip (cemForwardSol D hμ hσ U)).comp
      (ContinuousLinearMap.fst ℝ
        (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
        (EuclideanSpace ℝ (Fin m)))

/-- Continuous linear tangent forward state operator `(δσ, δU) ↦ u̇` solving
`B_σ[u̇, η] = forwardRhsL D δU η - cemGradFormCLM D δσ u η`. -/
def tangentForwardSolCLM
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin m)) →L[ℝ]
      W1p volume D.domain 2 :=
  (isCoercive_cemBilinForm D hμ hσ).solutionOfFunctional.comp (tangentForwardRhsCLM D hμ hσ U)

/-- Definitional unfolding of `tangentForwardSolCLM`. -/
theorem tangentForwardSolCLM_def
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    tangentForwardSolCLM D hμ hσ U =
      (isCoercive_cemBilinForm D hμ hσ).solutionOfFunctional.comp
        ((forwardRhsL D).comp
            (ContinuousLinearMap.snd ℝ
              (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
              (EuclideanSpace ℝ (Fin m))) -
          ((cemGradFormCLM D).flip (cemForwardSol D hμ hσ U)).comp
            (ContinuousLinearMap.fst ℝ
              (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
              (EuclideanSpace ℝ (Fin m)))) := by rfl

/-- Variational identity characterizing `tangentForwardSolCLM`. -/
theorem cemBilinForm_tangentForwardSolCLM_eq
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m))
    (δv : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m))
    (η : W1p volume D.domain 2) :
    cemBilinForm D σ (tangentForwardSolCLM D hμ hσ U δv) η =
      forwardRhsL D δv.2 η - cemGradFormCLM D δv.1 (cemForwardSol D hμ hσ U) η := by
  have h1 := (isCoercive_cemBilinForm D hμ hσ).apply_solutionOfFunctional_eq
    (tangentForwardRhsCLM D hμ hσ U δv) η
  have h2 : tangentForwardRhsCLM D hμ hσ U δv η =
      forwardRhsL D δv.2 η - cemGradFormCLM D δv.1 (cemForwardSol D hμ hσ U) η := by
    let F1 := (forwardRhsL D).comp
      (ContinuousLinearMap.snd ℝ
        (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
        (EuclideanSpace ℝ (Fin m)))
    let F2 := ((cemGradFormCLM D).flip (cemForwardSol D hμ hσ U)).comp
      (ContinuousLinearMap.fst ℝ
        (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
        (EuclideanSpace ℝ (Fin m)))
    have ha : (F1 - F2) δv = F1 δv - F2 δv := sub_apply F1 F2 δv
    have hb : (F1 δv - F2 δv) η = F1 δv η - F2 δv η := sub_apply (F1 δv) (F2 δv) η
    exact (congrArg (fun f : W1p volume D.domain 2 →L[ℝ] ℝ ↦ f η) ha).trans hb
  exact h1.trans h2

attribute [irreducible] tangentForwardSolCLM

/-- For pure voltage perturbations `(0, δU)`, `tangentForwardSolCLM` equals `cemForwardSol δU`. -/
theorem tangentForwardSolCLM_zero_fst
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U δU : EuclideanSpace ℝ (Fin m)) :
    tangentForwardSolCLM D hμ hσ U (0, δU) = cemForwardSol D hμ hσ δU := by
  refine eq_cemForwardSol_of_forall D hμ hσ fun η ↦ ?_
  rw [cemBilinForm_tangentForwardSolCLM_eq]
  have h0 : cemGradFormCLM D 0 (cemForwardSol D hμ hσ U) η = 0 := by
    rw [cemGradFormCLM_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ ⊤
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    simp only [hx, Pi.zero_apply, zero_mul]
  rw [h0, sub_zero]

private lemma ae_abs_Lp_top_le_norm
    (f : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), |f x| ≤ ‖f‖ := by
  have hmeas : AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) := Lp.aestronglyMeasurable f
  have hlt : eLpNormEssSup (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) < ⊤ := by
    rw [← eLpNorm_exponent_top hmeas]
    exact Lp.eLpNorm_lt_top f
  have hnorm : ‖f‖ = (eLpNormEssSup (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
  filter_upwards [ae_le_eLpNormEssSup (f := (f : EuclideanSpace ℝ (Fin n) → ℝ))
    (μ := volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))] with x hx
  rw [hnorm, ← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_mono hlt.ne hx

private lemma ae_half_le_of_dist_lt
    {σ₀ σ₁ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (hdist : ‖σ₁ - σ₀‖ ≤ μ / 2) :
    ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ / 2 ≤ σ₁ x := by
  filter_upwards [hσ₀, ae_abs_Lp_top_le_norm D (σ₁ - σ₀), Lp.coeFn_sub σ₁ σ₀] with x hx0 hnorm hsub
  rw [hsub, Pi.sub_apply, abs_le] at hnorm
  linarith

/-- Total extension of the forward CEM solution map around `(σ₀, U₀)`. -/
def forwardStateMap
    (σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : ℝ} (hμ : 0 < μ)
    (_hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (p : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m)) : W1p volume D.domain 2 := by
  classical
  exact if hp :
      ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ / 2 ≤ p.1 x then
    cemForwardSol D (half_pos hμ) hp p.2
  else
    0

/-- On `Metric.ball (σ₀, U₀) (μ / 2)`, `forwardStateMap` evaluates to `cemForwardSol`. -/
theorem forwardStateMap_eq_cemForwardSol_of_mem_ball
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    {U₀ : EuclideanSpace ℝ (Fin m)}
    {p : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m)}
    (hp_ball : p ∈ Metric.ball (σ₀, U₀) (μ / 2)) :
    ∃ hp : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ / 2 ≤ p.1 x,
      forwardStateMap D σ₀ hμ hσ₀ p = cemForwardSol D (half_pos hμ) hp p.2 := by
  have hdist : ‖p.1 - σ₀‖ ≤ μ / 2 := by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp_ball
    exact hp_ball.1.le
  have hp := ae_half_le_of_dist_lt D hσ₀ hdist
  refine ⟨hp, ?_⟩
  rw [forwardStateMap]
  exact dite_eq_left_of_eq_true (eq_true hp)

attribute [irreducible] forwardStateMap

/-- At `(σ₀, U₀)`, `forwardStateMap` agrees with `cemForwardSol D hμ hσ₀ U₀`. -/
theorem forwardStateMap_self
    (σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (U₀ : EuclideanSpace ℝ (Fin m)) :
    forwardStateMap D σ₀ hμ hσ₀ (σ₀, U₀) = cemForwardSol D hμ hσ₀ U₀ := by
  obtain ⟨hp, heq⟩ := forwardStateMap_eq_cemForwardSol_of_mem_ball D hμ hσ₀
    (Metric.mem_ball_self (half_pos hμ))
  rw [heq]
  exact eq_cemForwardSol_of_forall D hμ hσ₀ (cemBilinForm_cemForwardSol_eq D (half_pos hμ) hp U₀)

private lemma norm_forwardStateMap_sub_tangent_le_aux
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Bp B0 G : W →L[ℝ] W →L[ℝ] ℝ)
    (f1 f0 fdt : W →L[ℝ] ℝ)
    (u₁ u₀ udot : W)
    {cα L dσ dU : ℝ} (hcα : 0 < cα) (hL : 0 ≤ L) (hdσ : 0 ≤ dσ) (_hdU : 0 ≤ dU)
    (hudot_le : ‖udot‖ ≤ L * max dσ dU)
    (hlow_raw : cα * ‖u₁ - u₀ - udot‖ ^ 2 ≤ Bp (u₁ - u₀ - udot) (u₁ - u₀ - udot))
    (hup_raw : |G udot (u₁ - u₀ - udot)| ≤ dσ * ‖udot‖ * ‖u₁ - u₀ - udot‖)
    (h2 : Bp u₀ (u₁ - u₀ - udot) - B0 u₀ (u₁ - u₀ - udot) = G u₀ (u₁ - u₀ - udot))
    (h3 : Bp udot (u₁ - u₀ - udot) - B0 udot (u₁ - u₀ - udot) = G udot (u₁ - u₀ - udot))
    (hs1r : Bp u₁ (u₁ - u₀ - udot) = f1 (u₁ - u₀ - udot))
    (hs0r : B0 u₀ (u₁ - u₀ - udot) = f0 (u₁ - u₀ - udot))
    (hdtr : B0 udot (u₁ - u₀ - udot) = fdt (u₁ - u₀ - udot) - G u₀ (u₁ - u₀ - udot))
    (hrhs : f1 (u₁ - u₀ - udot) - f0 (u₁ - u₀ - udot) - fdt (u₁ - u₀ - udot) = 0) :
    ‖u₁ - u₀ - udot‖ ≤ (L / cα) * (max dσ dU) ^ 2 := by
  let r := u₁ - u₀ - udot
  have ha : Bp r r = Bp (u₁ - u₀) r - Bp udot r := by
    have h1 := congrArg (fun f : W →L[ℝ] ℝ ↦ f r) (Bp.map_sub (u₁ - u₀) udot)
    rwa [sub_apply] at h1
  have hb : Bp (u₁ - u₀) r = Bp u₁ r - Bp u₀ r := by
    have h1 := congrArg (fun f : W →L[ℝ] ℝ ↦ f r) (Bp.map_sub u₁ u₀)
    rwa [sub_apply] at h1
  rcases eq_or_lt_of_le (norm_nonneg r) with hr0 | hr_pos
  · change ‖r‖ ≤ _
    rw [← hr0]
    exact mul_nonneg (div_nonneg hL hcα.le) (sq_nonneg _)
  · have hres : Bp r r = -G udot r := by
      have h2' : Bp u₀ r = G u₀ r + B0 u₀ r := sub_eq_iff_eq_add.mp h2
      have h3' : Bp udot r = G udot r + B0 udot r := sub_eq_iff_eq_add.mp h3
      calc Bp r r = Bp (u₁ - u₀) r - Bp udot r := ha
        _ = (Bp u₁ r - Bp u₀ r) - Bp udot r := by rw [hb]
        _ = (Bp u₁ r - (G u₀ r + B0 u₀ r)) - (G udot r + B0 udot r) := by rw [h2', h3']
        _ = (f1 r - f0 r - fdt r) - G udot r := by
            rw [hs1r, hs0r, hdtr]
            ring
        _ = 0 - G udot r := by rw [hrhs]
        _ = -G udot r := zero_sub _
    have hup : -G udot r ≤ dσ * ‖udot‖ * ‖r‖ := (neg_le_abs _).trans hup_raw
    have hσ_le : dσ ≤ max dσ dU := le_max_left dσ dU
    have h1 : dσ * ‖udot‖ ≤ max dσ dU * (L * max dσ dU) :=
      mul_le_mul hσ_le hudot_le (norm_nonneg udot) ((le_refl 0).trans (hdσ.trans hσ_le))
    have h2' : (dσ * ‖udot‖) * ‖r‖ ≤ (max dσ dU * (L * max dσ dU)) * ‖r‖ :=
      mul_le_mul_of_nonneg_right h1 hr_pos.le
    have hmul : (cα * ‖r‖) * ‖r‖ ≤ (L * (max dσ dU) ^ 2) * ‖r‖ := by
      calc (cα * ‖r‖) * ‖r‖
          = cα * ‖r‖ ^ 2 := by ring
        _ ≤ Bp r r := hlow_raw
        _ = -G udot r := hres
        _ ≤ dσ * ‖udot‖ * ‖r‖ := hup
        _ ≤ (max dσ dU * (L * max dσ dU)) * ‖r‖ := h2'
        _ = (L * (max dσ dU) ^ 2) * ‖r‖ := by ring
    have hcancel : cα * ‖r‖ ≤ L * (max dσ dU) ^ 2 :=
      (mul_le_mul_iff_left₀ hr_pos).mp hmul
    change ‖r‖ ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hcα, mul_comm]
    exact hcancel

private lemma norm_forwardStateMap_sub_tangent_le
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (U₀ : EuclideanSpace ℝ (Fin m))
    {p : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m)}
    (hp_ball : p ∈ Metric.ball (σ₀, U₀) (μ / 2)) :
    ‖forwardStateMap D σ₀ hμ hσ₀ p - forwardStateMap D σ₀ hμ hσ₀ (σ₀, U₀) -
        tangentForwardSolCLM D hμ hσ₀ U₀ (p - (σ₀, U₀))‖ ≤
      (‖tangentForwardSolCLM D hμ hσ₀ U₀‖ / cemCoercivityConst D (μ / 2)) *
        ‖p - (σ₀, U₀)‖ ^ 2 := by
  obtain ⟨hp, hfp⟩ := forwardStateMap_eq_cemForwardSol_of_mem_ball D hμ hσ₀ hp_ball
  rw [hfp, forwardStateMap_self]
  let u₁ := cemForwardSol D (half_pos hμ) hp p.2
  let u₀ := cemForwardSol D hμ hσ₀ U₀
  let udot := tangentForwardSolCLM D hμ hσ₀ U₀ (p - (σ₀, U₀))
  let r := u₁ - u₀ - udot
  have hup_raw : |cemGradFormCLM D (p.1 - σ₀) udot r| ≤ ‖p.1 - σ₀‖ * ‖udot‖ * ‖r‖ :=
    (abs_cemGradFormCLM_le D (p.1 - σ₀) udot r).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le udot) (norm_nonneg _))
        (W1p.norm_gradient_le r) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hrhs : forwardRhsL D p.2 r - forwardRhsL D U₀ r -
      forwardRhsL D (p - (σ₀, U₀)).2 r = 0 := by
    have hlin := congrArg (fun f : W1p volume D.domain 2 →L[ℝ] ℝ ↦ f r)
      ((forwardRhsL D).map_sub p.2 U₀)
    rw [sub_apply] at hlin
    change forwardRhsL D p.2 r - forwardRhsL D U₀ r - forwardRhsL D (p.2 - U₀) r = 0
    rw [hlin]
    ring
  have hdtr := cemBilinForm_tangentForwardSolCLM_eq D hμ hσ₀ U₀ (p - (σ₀, U₀)) r
  exact norm_forwardStateMap_sub_tangent_le_aux
    (cemBilinForm D p.1) (cemBilinForm D σ₀) (cemGradFormCLM D (p.1 - σ₀))
    (forwardRhsL D p.2) (forwardRhsL D U₀) (forwardRhsL D (p - (σ₀, U₀)).2)
    u₁ u₀ udot (cemCoercivityConst_pos D (half_pos hμ)) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _)
    ((tangentForwardSolCLM D hμ hσ₀ U₀).le_opNorm _)
    (cemCoercivityConst_mul_norm_sq_le D (half_pos hμ) hp r)
    hup_raw
    (cemBilinForm_sub_apply D p.1 σ₀ u₀ r)
    (cemBilinForm_sub_apply D p.1 σ₀ udot r)
    (cemBilinForm_cemForwardSol_eq D (half_pos hμ) hp p.2 r)
    (cemBilinForm_cemForwardSol_eq D hμ hσ₀ U₀ r)
    hdtr
    hrhs

/-- **Fréchet Differentiability of the Forward CEM State Map**: `(σ, U) ↦ u(·; σ, U)` is
Fréchet differentiable at `(σ₀, U₀)` with derivative `tangentForwardSolCLM D hμ hσ₀ U₀`. -/
theorem hasFDerivAt_cemForwardSol
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (U₀ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (forwardStateMap D σ₀ hμ hσ₀) (tangentForwardSolCLM D hμ hσ₀ U₀) (σ₀, U₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hball : Metric.ball
      (0 : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin m)) (μ / 2) ∈
      𝓝 (0 : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin m)) :=
    Metric.ball_mem_nhds 0 (half_pos hμ)
  have hbigO : (fun h : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m) ↦
        forwardStateMap D σ₀ hμ hσ₀ ((σ₀, U₀) + h) - forwardStateMap D σ₀ hμ hσ₀ (σ₀, U₀) -
          tangentForwardSolCLM D hμ hσ₀ U₀ h) =O[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖tangentForwardSolCLM D hμ hσ₀ U₀‖ / cemCoercivityConst D (μ / 2),
      Filter.mem_of_superset hball fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hh
    have hh_ball : (σ₀, U₀) + h ∈ Metric.ball (σ₀, U₀) (μ / 2) := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hh
    have hest := norm_forwardStateMap_sub_tangent_le D hμ hσ₀ U₀ hh_ball
    rw [add_sub_cancel_left] at hest
    change ‖_‖ ≤ _ * |‖h‖ ^ 2|
    rw [abs_of_nonneg (sq_nonneg ‖h‖)]
    exact hest
  have hlittle : (fun h : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m) ↦ ‖h‖ ^ 2) =o[𝓝 0] fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds
      (0 : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin m)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    change |‖h‖ ^ 2| ≤ c * ‖h‖
    rw [abs_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hbigO.trans_isLittleO hlittle

end TangentForwardState

/-! ### 2. Fréchet Gradients `\eqref{grad_A}`–`\eqref{grad_U}` and Theorem 1 -/

section ProblemKFrechetDerivative

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Conductivity component of the Fréchet gradient of `𝒦` (`\eqref{grad_A}`):
`𝒦'_σ(σ, U)(x) = -∑ j, ⟪∇ψ^j(x), ∇u^j(x)⟫_ℝ`. -/
def frechetGradSigma
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ -∑ j : Fin m,
    ⟪W1p.gradient (cemAdjointSol D hμ hσ (rotVec j U)
        (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)) x,
      W1p.gradient (cemForwardSol D hμ hσ (rotVec j U)) x⟫_ℝ

/-- Definitional unfolding of `frechetGradSigma`. -/
theorem frechetGradSigma_def
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U : EuclideanSpace ℝ (Fin m)) :
    frechetGradSigma D hμ hσ I_mat U =
      fun x ↦ -∑ j : Fin m,
        ⟪W1p.gradient (cemAdjointSol D hμ hσ (rotVec j U)
            (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)) x,
          W1p.gradient (cemForwardSol D hμ hσ (rotVec j U)) x⟫_ℝ := by rfl

attribute [irreducible] frechetGradSigma

private lemma integrable_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (integrable_zero α ℝ μ : Integrable (fun _ ↦ (0 : ℝ)) μ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of `frechetGradSigma` on `Q`. -/
theorem integrable_frechetGradSigma
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U : EuclideanSpace ℝ (Fin m)) :
    Integrable (frechetGradSigma D hμ hσ I_mat U)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [frechetGradSigma_def]
  exact (integrable_sum_finset Finset.univ _ fun j _ ↦ L2.integrable_inner _ _).neg

/-- Integrability of `δσ * frechetGradSigma` on `Q` for any perturbation `δσ ∈ L^∞(Q)`. -/
theorem integrable_mul_frechetGradSigma
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U : EuclideanSpace ℝ (Fin m))
    (δσ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun x ↦ δσ x * frechetGradSigma D hμ hσ I_mat U x)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
  (Lp.memLp δσ).integrable_mul
    (memLp_one_iff_integrable.mpr (integrable_frechetGradSigma D hμ hσ I_mat U))

private lemma integral_mul_frechetGradSigma_term_eq
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    (δσ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (U_j I_j : EuclideanSpace ℝ (Fin m))
    (uj ψj udotj : W1p volume D.domain 2)
    (hadj : cemBilinForm D σ ψj udotj = adjointRhs D U_j uj I_j udotj)
    (htan : cemBilinForm D σ udotj ψj = -cemGradFormCLM D δσ uj ψj) :
    (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
      -(δσ x * ⟪W1p.gradient ψj x, W1p.gradient uj x⟫_ℝ)) =
    adjointRhs D U_j uj I_j udotj := by
  have h1 : (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
      -(δσ x * ⟪W1p.gradient ψj x, W1p.gradient uj x⟫_ℝ)) =
      -(∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
        δσ x * ⟪W1p.gradient ψj x, W1p.gradient uj x⟫_ℝ) :=
    integral_neg _
  have h2 : -(∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
      δσ x * ⟪W1p.gradient ψj x, W1p.gradient uj x⟫_ℝ) =
      -cemGradFormCLM D δσ ψj uj :=
    congrArg Neg.neg (cemGradFormCLM_apply D δσ ψj uj).symm
  have h3 : -cemGradFormCLM D δσ ψj uj = -cemGradFormCLM D δσ uj ψj :=
    congrArg Neg.neg (cemGradFormCLM_symm D δσ ψj uj)
  exact h1.trans (h2.trans (h3.trans (htan.symm.trans
    ((cemBilinForm_symm D σ udotj ψj).trans hadj))))

/-- Adjoint duality identity relating `∫_Q δσ · 𝒦'_σ` to the tangent forward states and adjoint
right-hand sides. -/
theorem integral_mul_frechetGradSigma_eq
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U : EuclideanSpace ℝ (Fin m))
    (δσ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
        δσ x * frechetGradSigma D hμ hσ I_mat U x) =
      ∑ j : Fin m, adjointRhs D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)
        (tangentForwardSolCLM D hμ hσ (rotVec j U) (δσ, 0)) := by
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin m)), Integrable
      (fun x ↦ -(δσ x *
        ⟪W1p.gradient (cemAdjointSol D hμ hσ (rotVec j U)
            (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)) x,
          W1p.gradient (cemForwardSol D hμ hσ (rotVec j U)) x⟫_ℝ))
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) := fun j _ ↦
    ((Lp.memLp δσ).integrable_mul
      (memLp_one_iff_integrable.mpr (L2.integrable_inner _ _))).neg
  have hrew : (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
      δσ x * frechetGradSigma D hμ hσ I_mat U x) =
      ∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
        ∑ j : Fin m, -(δσ x *
          ⟪W1p.gradient (cemAdjointSol D hμ hσ (rotVec j U)
              (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)) x,
            W1p.gradient (cemForwardSol D hμ hσ (rotVec j U)) x⟫_ℝ) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    rw [frechetGradSigma_def]
    dsimp only
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hrew, integral_sum_finset Finset.univ _ hint_j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : forwardRhsL D (0 : EuclideanSpace ℝ (Fin m))
      (cemAdjointSol D hμ hσ (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)) = 0 :=
    (forwardRhsL_apply D (0 : EuclideanSpace ℝ (Fin m)) _).trans
      (Finset.sum_eq_zero fun _ _ ↦ by simp)
  have htan : cemBilinForm D σ
      (tangentForwardSolCLM D hμ hσ (rotVec j U) (δσ, 0))
      (cemAdjointSol D hμ hσ (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)) =
      -cemGradFormCLM D δσ (cemForwardSol D hμ hσ (rotVec j U))
        (cemAdjointSol D hμ hσ (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)) :=
    (cemBilinForm_tangentForwardSolCLM_eq D hμ hσ (rotVec j U) (δσ, 0) _).trans
      ((congrArg (· - _) h0).trans (zero_sub _))
  exact integral_mul_frechetGradSigma_term_eq D δσ (rotVec j U) (I_mat j)
    (cemForwardSol D hμ hσ (rotVec j U))
    (cemAdjointSol D hμ hσ (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j))
    (tangentForwardSolCLM D hμ hσ (rotVec j U) (δσ, 0))
    (cemBilinForm_cemAdjointSol_eq D hμ hσ (rotVec j U)
      (cemForwardSol D hμ hσ (rotVec j U)) (I_mat j)
      (tangentForwardSolCLM D hμ hσ (rotVec j U) (δσ, 0)))
    htan

/-- Voltage component of the Fréchet gradient of `𝒦` (`\eqref{grad_U}`):
`𝒦'_U(σ, U)_k = ∑_{j,l} 2 (I_l(U^j) - I^j_l) I_l(e_{θ_{kj}}) + 2 β (U_k - U^*_k)`. -/
def frechetGradU
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm fun k ↦
    (∑ j : Fin m, ∑ l : Fin m,
      2 * (elecCurrentFlux D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) l - I_mat j l) *
        elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1)
          (cemForwardSol D hμ hσ (EuclideanSpace.single (rotIndex k j) 1)) l) +
    2 * β * (U k - U_star k)

/-- Coordinate evaluation of `frechetGradU`. -/
@[simp, grind =]
theorem frechetGradU_apply
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    frechetGradU D hμ hσ I_mat U_star β U k =
      (∑ j : Fin m, ∑ l : Fin m,
        2 * (elecCurrentFlux D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) l - I_mat j l) *
          elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1)
            (cemForwardSol D hμ hσ (EuclideanSpace.single (rotIndex k j) 1)) l) +
      2 * β * (U k - U_star k) := by rfl

attribute [irreducible] frechetGradU

/-- Total Fréchet derivative continuous linear functional `𝒦'(σ, U)` on `L^∞(Q) × ℝᵐ`. -/
def costFunctionalKFDerivCLM
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) :
    (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
  let g := frechetGradSigma D hμ hσ I_mat U
  let hint := integrable_frechetGradSigma D hμ hσ I_mat U
  let dSigmaL :
      Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun δσ ↦
          ∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))), δσ x * g x
        map_add' := fun δσ₁ δσ₂ ↦ by
          have hcongr : (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
              (δσ₁ + δσ₂) x * g x) =
              ∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
                (δσ₁ x * g x + δσ₂ x * g x) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add δσ₁ δσ₂] with x hx
            rw [hx, Pi.add_apply, add_mul]
          rw [hcongr, integral_add
            (integrable_mul_frechetGradSigma D hμ hσ I_mat U δσ₁)
            (integrable_mul_frechetGradSigma D hμ hσ I_mat U δσ₂)]
        map_smul' := fun c δσ ↦ by
          have hcongr : (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
              (c • δσ) x * g x) =
              ∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
                c * (δσ x * g x) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c δσ] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [hcongr, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))), ‖g x‖)
      (fun δσ ↦ by
        rw [Real.norm_eq_abs]
        refine abs_integral_le_integral_abs.trans ?_
        have hdom : (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))), |δσ x * g x|) ≤
            ∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))), ‖δσ‖ * ‖g x‖ := by
          refine integral_mono_ae
            (integrable_mul_frechetGradSigma D hμ hσ I_mat U δσ).abs
            (hint.norm.const_mul ‖δσ‖) ?_
          filter_upwards [ae_abs_Lp_top_le_norm D δσ] with x hx
          rw [abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
        rw [integral_const_mul, mul_comm] at hdom
        exact hdom)
  dSigmaL.comp
      (ContinuousLinearMap.fst ℝ
        (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
        (EuclideanSpace ℝ (Fin m))) +
    (innerSL ℝ (frechetGradU D hμ hσ I_mat U_star β U)).comp
      (ContinuousLinearMap.snd ℝ
        (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
        (EuclideanSpace ℝ (Fin m)))

/-- Evaluation of `costFunctionalKFDerivCLM` on `(δσ, δU)`. -/
@[simp, grind =]
theorem costFunctionalKFDerivCLM_apply
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m))
    (δv : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m)) :
    costFunctionalKFDerivCLM D hμ hσ I_mat U_star β U δv =
      (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
          δv.1 x * frechetGradSigma D hμ hσ I_mat U x) +
        ⟪frechetGradU D hμ hσ I_mat U_star β U, δv.2⟫_ℝ := by rfl

attribute [irreducible] costFunctionalKFDerivCLM

/-- Total extension of `costFunctionalK` on the neighborhood of `(σ₀, U₀)`. -/
def costFunctionalKMap
    (σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : ℝ} (hμ : 0 < μ)
    (_hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ)
    (p : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m)) : ℝ := by
  classical
  exact if hp :
      ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ / 2 ≤ p.1 x then
    costFunctionalK D (half_pos hμ) hp I_mat U_star β p.2
  else
    0

/-- On `Metric.ball (σ₀, U₀) (μ / 2)`, `costFunctionalKMap` agrees with `costFunctionalK`. -/
theorem costFunctionalKMap_eq_costFunctionalK_of_mem_ball
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) {U₀ : EuclideanSpace ℝ (Fin m)}
    {p : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m)}
    (hp_ball : p ∈ Metric.ball (σ₀, U₀) (μ / 2)) :
    ∃ hp : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ / 2 ≤ p.1 x,
      costFunctionalKMap D σ₀ hμ hσ₀ I_mat U_star β p =
        costFunctionalK D (half_pos hμ) hp I_mat U_star β p.2 := by
  have hdist : ‖p.1 - σ₀‖ ≤ μ / 2 := by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp_ball
    exact hp_ball.1.le
  have hp := ae_half_le_of_dist_lt D hσ₀ hdist
  refine ⟨hp, ?_⟩
  rw [costFunctionalKMap]
  exact dite_eq_left_of_eq_true (eq_true hp)

attribute [irreducible] costFunctionalKMap

/-- At `(σ₀, U₀)`, `costFunctionalKMap` equals `costFunctionalK D hμ hσ₀ I_mat U_star β U₀`. -/
theorem costFunctionalKMap_self
    (σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m)) :
    costFunctionalKMap D σ₀ hμ hσ₀ I_mat U_star β (σ₀, U₀) =
      costFunctionalK D hμ hσ₀ I_mat U_star β U₀ := by
  obtain ⟨hp, heq⟩ := costFunctionalKMap_eq_costFunctionalK_of_mem_ball D hμ hσ₀ I_mat U_star β
    (Metric.mem_ball_self (half_pos hμ))
  rw [heq, costFunctionalK_def, costFunctionalK_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [eq_cemForwardSol_of_forall D hμ hσ₀
    (cemBilinForm_cemForwardSol_eq D (half_pos hμ) hp (rotVec j U₀))]

private lemma hasFDerivAt_real_sq (a : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ x ^ 2) ((2 * a) • ContinuousLinearMap.id ℝ ℝ) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : ℝ ↦ (a + h) ^ 2 - a ^ 2 -
      ((2 * a) • ContinuousLinearMap.id ℝ ℝ) h) = fun h : ℝ ↦ h ^ 2 := by
    ext h
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  change |h ^ 2| ≤ c * ‖h‖
  rw [abs_of_nonneg (sq_nonneg h), Real.norm_eq_abs, sq, ← abs_mul_abs_self h]
  exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)

private noncomputable def costRotShiftL :
    Fin m →
      (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin m)) := fun j ↦
  (ContinuousLinearMap.fst ℝ
      (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
      (EuclideanSpace ℝ (Fin m))).prod
    ((rotVecL j).comp
      (ContinuousLinearMap.snd ℝ
        (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
        (EuclideanSpace ℝ (Fin m))))

private lemma costRotShiftL_apply (j : Fin m)
    (p : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m)) :
    costRotShiftL D j p = (p.1, rotVec j p.2) := by
  dsimp only [costRotShiftL]
  rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', rotVecL_apply]

private noncomputable def costDFAux
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m)) :
    (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
  let sndL := ContinuousLinearMap.snd ℝ
    (Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (EuclideanSpace ℝ (Fin m))
  let dStateL : Fin m → _ →L[ℝ] W1p volume D.domain 2 := fun j ↦
    (tangentForwardSolCLM D hμ hσ₀ (rotVec j U₀)).comp (costRotShiftL D j)
  let dFluxL : Fin m → _ →L[ℝ] EuclideanSpace ℝ (Fin m) := fun j ↦
    (elecCurrentFluxL D).comp (((rotVecL j).comp sndL).prod (dStateL j))
  let dResL : Fin m → Fin m → _ →L[ℝ] ℝ := fun j l ↦
    (EuclideanSpace.proj (𝕜 := ℝ) l).comp (dFluxL j)
  let res0 : Fin m → Fin m → ℝ := fun j l ↦
    elecCurrentFlux D (rotVec j U₀) (cemForwardSol D hμ hσ₀ (rotVec j U₀)) l - I_mat j l
  (∑ j : Fin m, ∑ l : Fin m, (2 * res0 j l) • dResL j l) +
    β • ∑ k : Fin m, (2 * (U₀ k - U_star k)) •
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)

private lemma hasFDerivAt_costFunctionalK_aux
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt
      (fun p : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
          EuclideanSpace ℝ (Fin m) ↦
        (∑ j : Fin m, ∑ l : Fin m,
          ((EuclideanSpace.proj (𝕜 := ℝ) l)
            (elecCurrentFluxL D (rotVec j p.2, forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j p))) -
            I_mat j l) ^ 2) +
          β * ∑ k : Fin m, ((EuclideanSpace.proj (𝕜 := ℝ) k) p.2 - U_star k) ^ 2)
      (costDFAux D hμ hσ₀ I_mat U_star β U₀) (σ₀, U₀) := by
  let Linf := ↥(Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
  let V := EuclideanSpace ℝ (Fin m)
  let sndL : (Linf × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ Linf V
  let dStateL : Fin m → (Linf × V) →L[ℝ] W1p volume D.domain 2 := fun j ↦
    (tangentForwardSolCLM D hμ hσ₀ (rotVec j U₀)).comp (costRotShiftL D j)
  let dFluxL : Fin m → (Linf × V) →L[ℝ] V := fun j ↦
    (elecCurrentFluxL D).comp (((rotVecL j).comp sndL).prod (dStateL j))
  let dResL : Fin m → Fin m → (Linf × V) →L[ℝ] ℝ := fun j l ↦
    (EuclideanSpace.proj (𝕜 := ℝ) l).comp (dFluxL j)
  let res0 : Fin m → Fin m → ℝ := fun j l ↦
    elecCurrentFlux D (rotVec j U₀) (cemForwardSol D hμ hσ₀ (rotVec j U₀)) l - I_mat j l
  have hterm1_sum : HasFDerivAt
      (∑ j : Fin m, ∑ l : Fin m, fun p : Linf × V ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) l)
          (elecCurrentFluxL D (rotVec j p.2, forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j p))) -
          I_mat j l) ^ 2)
      (∑ j : Fin m, ∑ l : Fin m, (2 * res0 j l) • dResL j l) (σ₀, U₀) := by
    refine HasFDerivAt.sum fun j _ ↦ HasFDerivAt.sum fun l _ ↦ ?_
    have hcem := hasFDerivAt_cemForwardSol D hμ hσ₀ (rotVec j U₀)
    rw [← costRotShiftL_apply D j (σ₀, U₀)] at hcem
    have hu : HasFDerivAt (fun p : Linf × V ↦ forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j p))
        (dStateL j) (σ₀, U₀) :=
      hcem.comp (σ₀, U₀) (costRotShiftL D j).hasFDerivAt
    have hflux_raw : HasFDerivAt
        (fun p : Linf × V ↦
          elecCurrentFluxL D
            (((rotVecL j).comp sndL) p, forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j p)))
        (dFluxL j) (σ₀, U₀) :=
      (elecCurrentFluxL D).hasFDerivAt.comp (σ₀, U₀)
        (((rotVecL j).comp sndL).hasFDerivAt.prodMk hu)
    have hflux : HasFDerivAt
        (fun p : Linf × V ↦
          elecCurrentFluxL D (rotVec j p.2, forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j p)))
        (dFluxL j) (σ₀, U₀) :=
      hflux_raw.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
        dsimp only [sndL]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', rotVecL_apply])
    have hres : HasFDerivAt
        (fun p : Linf × V ↦
          (EuclideanSpace.proj (𝕜 := ℝ) l)
            (elecCurrentFluxL D (rotVec j p.2, forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j p))) -
          I_mat j l)
        (dResL j l) (σ₀, U₀) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp (σ₀, U₀) hflux).sub_const (I_mat j l)
    have hval0 :
        (EuclideanSpace.proj (𝕜 := ℝ) l)
          (elecCurrentFluxL D (rotVec j (σ₀, U₀).2,
            forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j (σ₀, U₀)))) -
        I_mat j l = res0 j l := by
      rw [costRotShiftL_apply, forwardStateMap_self, ← elecCurrentFlux_def]
      rfl
    have hsq_base : HasFDerivAt (fun x : ℝ ↦ x ^ 2)
        ((2 * res0 j l) • ContinuousLinearMap.id ℝ ℝ)
        ((EuclideanSpace.proj (𝕜 := ℝ) l)
          (elecCurrentFluxL D (rotVec j (σ₀, U₀).2,
            forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j (σ₀, U₀)))) - I_mat j l) := by
      rw [hval0]
      exact hasFDerivAt_real_sq (res0 j l)
    have hsq := hsq_base.comp (σ₀, U₀) hres
    refine hsq.congr_fderiv ?_
    refine DFunLike.ext _ _ fun δv ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
  have hterm1 : HasFDerivAt
      (fun p : Linf × V ↦ ∑ j : Fin m, ∑ l : Fin m,
        ((EuclideanSpace.proj (𝕜 := ℝ) l)
          (elecCurrentFluxL D (rotVec j p.2, forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j p))) -
          I_mat j l) ^ 2)
      (∑ j : Fin m, ∑ l : Fin m, (2 * res0 j l) • dResL j l) (σ₀, U₀) :=
    hterm1_sum.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp only [Finset.sum_apply])
  have hterm2_sum : HasFDerivAt
      (β • ∑ k : Fin m, fun p : Linf × V ↦ ((EuclideanSpace.proj (𝕜 := ℝ) k) p.2 - U_star k) ^ 2)
      (β • ∑ k : Fin m, (2 * (U₀ k - U_star k)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)) (σ₀, U₀) := by
    refine HasFDerivAt.const_smul (HasFDerivAt.sum fun k _ ↦ ?_) β
    have hk0 : HasFDerivAt
        (fun p : Linf × V ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) p.2 - U_star k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL) (σ₀, U₀) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL).hasFDerivAt).sub_const (U_star k)
    have hk := (hasFDerivAt_real_sq (U₀ k - U_star k)).comp (σ₀, U₀) hk0
    refine hk.congr_fderiv ?_
    refine DFunLike.ext _ _ fun δv ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
  have hterm2 : HasFDerivAt
      (fun p : Linf × V ↦ β * ∑ k : Fin m, ((EuclideanSpace.proj (𝕜 := ℝ) k) p.2 - U_star k) ^ 2)
      (β • ∑ k : Fin m, (2 * (U₀ k - U_star k)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)) (σ₀, U₀) :=
    hterm2_sum.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul])
  exact hterm1.add hterm2

private lemma costDFAux_apply
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m))
    (δσ' : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (δU' : EuclideanSpace ℝ (Fin m)) :
    costDFAux D hμ hσ₀ I_mat U_star β U₀ (δσ', δU') =
      (∑ j : Fin m, ∑ l : Fin m,
        2 * (elecCurrentFlux D (rotVec j U₀) (cemForwardSol D hμ hσ₀ (rotVec j U₀)) l -
            I_mat j l) *
          elecCurrentFluxL D (rotVec j δU',
            tangentForwardSolCLM D hμ hσ₀ (rotVec j U₀) (δσ', rotVec j δU')) l) +
      β * ∑ k : Fin m, 2 * (U₀ k - U_star k) * δU' k := by
  dsimp only [costDFAux]
  simp only [add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply,
    rotVecL_apply, costRotShiftL_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private lemma costDFAux_fst_eq
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m))
    (δσ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    costDFAux D hμ hσ₀ I_mat U_star β U₀ (δσ, (0 : EuclideanSpace ℝ (Fin m))) =
      ∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
        δσ x * frechetGradSigma D hμ hσ₀ I_mat U₀ x := by
  rw [costDFAux_apply, integral_mul_frechetGradSigma_eq D hμ hσ₀ I_mat U₀ δσ]
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjointRhs_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hflux0 : elecCurrentFluxL D
      (rotVec j (0 : EuclideanSpace ℝ (Fin m)),
        tangentForwardSolCLM D hμ hσ₀ (rotVec j U₀)
          (δσ, rotVec j (0 : EuclideanSpace ℝ (Fin m)))) l =
      -(1 / D.impedances l) *
        elecIntegralL D l
          (tangentForwardSolCLM D hμ hσ₀ (rotVec j U₀) (δσ, (0 : EuclideanSpace ℝ (Fin m)))) := by
    have hrz : rotVec j (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
      (rotVecL_apply j 0).symm.trans (rotVecL j).map_zero
    rw [hrz, ← elecCurrentFlux_def, elecCurrentFlux_apply, PiLp.zero_apply,
      mul_zero, zero_sub]
    exact (mul_neg _ _).trans ((congrArg (fun x : ℝ ↦ -(x *
      elecIntegralL D l
        (tangentForwardSolCLM D hμ hσ₀ (rotVec j U₀) (δσ, (0 : EuclideanSpace ℝ (Fin m))))))
      (one_div (D.impedances l)).symm).trans (neg_mul _ _).symm)
  rw [hflux0]
  ring

private lemma costDFAux_snd_term_eq
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    costDFAux D hμ hσ₀ I_mat U_star β U₀
        ((0 : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))),
          EuclideanSpace.single k (1 : ℝ)) =
      frechetGradU D hμ hσ₀ I_mat U_star β U₀ k := by
  rw [costDFAux_apply, frechetGradU_apply]
  simp only [rotVec_single, tangentForwardSolCLM_zero_fst, PiLp.single_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← elecCurrentFlux_def]
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one]
      ring
    · intro i _ hik
      simp only [hik, ↓reduceIte, mul_zero]
    · intro hk_mem
      exact absurd (Finset.mem_univ k) hk_mem

private lemma costDFAux_snd_eq
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m))
    (δU : EuclideanSpace ℝ (Fin m)) :
    costDFAux D hμ hσ₀ I_mat U_star β U₀
        ((0 : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))), δU) =
      ⟪frechetGradU D hμ hσ₀ I_mat U_star β U₀, δU⟫_ℝ := by
  let Linf := ↥(Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
  have hdecomp : δU = ∑ k : Fin m, (δU k) • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact (ite_eq_left (Finset.mem_univ i)).symm.trans
      (Finset.sum_ite_eq Finset.univ i fun x ↦ δU.ofLp x).symm
  have hvec : ((0 : Linf), δU) =
      ∑ k : Fin m, (δU k) • ((0 : Linf), EuclideanSpace.single k (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    · exact hdecomp.trans (by simp only [Prod.snd_sum, Prod.smul_snd])
  have hlinU : costDFAux D hμ hσ₀ I_mat U_star β U₀ ((0 : Linf), δU) =
      ∑ k : Fin m, (δU k) *
        costDFAux D hμ hσ₀ I_mat U_star β U₀ ((0 : Linf), EuclideanSpace.single k (1 : ℝ)) :=
    (congrArg (costDFAux D hμ hσ₀ I_mat U_star β U₀) hvec).trans
      ((map_sum (costDFAux D hμ hσ₀ I_mat U_star β U₀) _ _).trans
        (Finset.sum_congr rfl fun k _ ↦
          ((costDFAux D hμ hσ₀ I_mat U_star β U₀).map_smul (δU k) _).trans
            (smul_eq_mul _ _)))
  have hinner : ⟪frechetGradU D hμ hσ₀ I_mat U_star β U₀, δU⟫_ℝ =
      ∑ k : Fin m, (δU k) * frechetGradU D hμ hσ₀ I_mat U_star β U₀ k := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
  exact hlinU.trans ((Finset.sum_congr rfl fun k _ ↦
    congrArg ((δU k) * ·) (costDFAux_snd_term_eq D hμ hσ₀ I_mat U_star β U₀ k)).trans hinner.symm)

private lemma costDFAux_eq_costFunctionalKFDerivCLM
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m)) :
    costDFAux D hμ hσ₀ I_mat U_star β U₀ =
      costFunctionalKFDerivCLM D hμ hσ₀ I_mat U_star β U₀ := by
  let Linf := ↥(Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
  let V := EuclideanSpace ℝ (Fin m)
  refine DFunLike.ext _ _ fun p ↦ ?_
  have hsplit : p = (p.1, (0 : V)) + ((0 : Linf), p.2) :=
    Prod.ext (add_zero p.1).symm (zero_add p.2).symm
  rw [hsplit, map_add, map_add, costFunctionalKFDerivCLM_apply, costFunctionalKFDerivCLM_apply]
  dsimp only
  have hzero_int : (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
      (0 : Linf) x * frechetGradSigma D hμ hσ₀ I_mat U₀ x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ ⊤
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    simp only [hx, Pi.zero_apply, zero_mul]
  rw [inner_zero_right, add_zero, hzero_int, zero_add]
  exact congrArg₂ (· + ·) (costDFAux_fst_eq D hμ hσ₀ I_mat U_star β U₀ p.1)
    (costDFAux_snd_eq D hμ hσ₀ I_mat U_star β U₀ p.2)

/-- **Theorem 1 (Fréchet Differentiability of `𝒦`)**: at every `(σ₀, U₀)` with `σ₀ ≥ μ > 0`
a.e., `𝒦` is Fréchet differentiable with Fréchet derivative `costFunctionalKFDerivCLM`. -/
theorem hasFDerivAt_costFunctionalK
    {σ₀ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₀ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₀ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U₀ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (costFunctionalKMap D σ₀ hμ hσ₀ I_mat U_star β)
      (costFunctionalKFDerivCLM D hμ hσ₀ I_mat U_star β U₀) (σ₀, U₀) := by
  let Linf := ↥(Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
  let V := EuclideanSpace ℝ (Fin m)
  have hev : costFunctionalKMap D σ₀ hμ hσ₀ I_mat U_star β =ᶠ[𝓝 (σ₀, U₀)]
      fun p : Linf × V ↦
        (∑ j : Fin m, ∑ l : Fin m,
          ((EuclideanSpace.proj (𝕜 := ℝ) l)
            (elecCurrentFluxL D (rotVec j p.2, forwardStateMap D σ₀ hμ hσ₀ (costRotShiftL D j p))) -
            I_mat j l) ^ 2) +
          β * ∑ k : Fin m, ((EuclideanSpace.proj (𝕜 := ℝ) k) p.2 - U_star k) ^ 2 := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (σ₀, U₀) (half_pos hμ)) fun p hp_ball ↦ ?_
    change costFunctionalKMap D σ₀ hμ hσ₀ I_mat U_star β p = _
    obtain ⟨hp, hK⟩ :=
      costFunctionalKMap_eq_costFunctionalK_of_mem_ball D hμ hσ₀ I_mat U_star β hp_ball
    have hball_j : ∀ j : Fin m, (p.1, rotVec j p.2) ∈ Metric.ball (σ₀, rotVec j U₀) (μ / 2) := by
      intro j
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp_ball ⊢
      refine ⟨hp_ball.1, ?_⟩
      change ‖rotVec j p.2 - rotVec j U₀‖ < μ / 2
      have hlin : rotVec j p.2 - rotVec j U₀ = rotVec j (p.2 - U₀) := by
        simpa only [rotVecL_apply] using ((rotVecL j).map_sub p.2 U₀).symm
      rw [hlin, norm_rotVec]
      exact hp_ball.2
    rw [hK, costFunctionalK_def]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      obtain ⟨hpj, hfj⟩ := forwardStateMap_eq_cemForwardSol_of_mem_ball D hμ hσ₀ (hball_j j)
      rw [costRotShiftL_apply, hfj, elecCurrentFlux_def]
      rfl
    · congr 1
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
  rw [← costDFAux_eq_costFunctionalKFDerivCLM D hμ hσ₀ I_mat U_star β U₀]
  exact (hasFDerivAt_costFunctionalK_aux D hμ hσ₀ I_mat U_star β U₀).congr_of_eventuallyEq hev

end ProblemKFrechetDerivative

end Papers.arxiv_2509_02050
