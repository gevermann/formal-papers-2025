module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.AlmostPressurelessEulerian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lagrangian Almost-Pressureless Navier–Stokes–Fourier System: Master Closure

Formalization of the end of Section 3.3 (`\label{nsf:028}`–`\label{nsf:032}`) of Xin Liu,
*Viscous pressureless flows with free boundary in one space dimension: The constant viscosity
case*, `arXiv:2504.05130`.

## Main Definitions and Theorems

- `LagrangianNSFSol.thetatCubicBaseCoeff` & `LagrangianNSFSol.thetatRemainderFactor`: Explicit
  coefficients independent of $M, T, t$ in the weighted $\Theta_t$ estimate.
- `LagrangianNSFSol.nsf_thetat_energy_bound`: Weighted thermal-rate energy and dissipation bound
  `\eqref{nsf:028}` in terms of $\mathcal{E}_0 + \mathcal{E}_0^3$ and $M^{-4}\,\mathcal{E}(t)$.
- `LagrangianNSFSol.nsfMasterBaseCoeff` & `LagrangianNSFSol.nsfMasterRemainder`: Explicit
  monotone coefficients in the nonlinear master energy inequality `\eqref{nsf:029}`.
- `LagrangianNSFSol.nsf_master_energy_ineq`: Master nonlinear energy inequality `\eqref{nsf:029}`.
- `LagrangianNSFSol.nsfEnergyBound` & `LagrangianNSFSol.nsfThresholdM`: Explicit uniform energy
  ceiling $B_{\mathcal{E}}$ and large-parameter threshold $M_0$ depending only on the initial
  data and $(\mu, \kappa)$.
- `LagrangianNSFSol.nsf_energy_closed_on_interval` &
  `LagrangianNSFSol.nsf_global_apriori_and_energy`: Global continuity bootstrap (`\label{nsf:030}`–
  `\label{nsf:032}`) closing both the *a priori* temperature integral bound `\eqref{asmp:aprior}`
  and the uniform weighted energy bound $\mathcal{E}(t) < B_{\mathcal{E}}$ for all $t \ge 0$.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccCl {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceCl {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma hasDerivWithinAt_cl_Icc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (-1 : ℝ)..1, G x t)
      (∫ x in (-1 : ℝ)..1, Gt x t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Icc
    (F := fun r x ↦ G x r) (Ft := fun r x ↦ Gt x r)
    (fun _ hr ↦ sliceCl hG_cont hr)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht x hx ↦ hG_deriv x hx t ht) ht₀

private lemma contOn_space_integral_cl {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, g x s) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ₀, hδ₀_pos, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hg.mono fun _ (hp : _ ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1)) ↦ ⟨hp.1, hp.2.1⟩))
    (ε / 4) (by linarith)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [← intervalIntegral.integral_sub (intIccCl (by norm_num) (sliceCl hg hs))
    (intIccCl (by norm_num) (sliceCl hg ht₀))]
  calc
    |∫ x in (-1 : ℝ)..1, (g x s - g x t₀)|
        ≤ ∫ x in (-1 : ℝ)..1, |g x s - g x t₀| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (intIccCl (by norm_num) ((sliceCl hg hs).sub (sliceCl hg ht₀)).abs)
            intervalIntegrable_const fun x hx ↦ ?_
          have habs := abs_le.mp (hdist.le.trans (min_le_right _ _))
          refine (hmod (x, s) ⟨hx, hs, by linarith⟩ (x, t₀) ⟨hx, ht₀, by linarith⟩ ?_).le
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
    _ = ε / 2 := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ < ε := by linarith

private lemma hasDerivWithinAt_integral_right_Ici_cl {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ ∫ τ in (0 : ℝ)..r, f τ) (f s) (Set.Ici 0) s := by
  have hint0 : IntervalIntegrable f volume 0 s := intIccCl hs (hf.mono fun _ h ↦ h.1)
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · exact intervalIntegral.integral_hasDerivWithinAt_right hint0
      ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
        (hf.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
          measurableSet_Ioo⟩ ((hf 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · exact (intervalIntegral.integral_hasDerivAt_right hint0
      ((hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos)
      (hf.continuousAt (Ici_mem_nhds hs_pos))).hasDerivWithinAt

private lemma antitone_gronwall_cl {E E' r W D F : ℝ → ℝ}
    (hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Set.Ici 0) s)
    (hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (r s * W s) (Set.Ici 0) s)
    (hW_nonneg : ∀ s ≥ 0, 0 ≤ W s)
    (hD_cont : ContinuousOn D (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    {T : ℝ} (hineq : ∀ s ∈ Set.Icc (0 : ℝ) T, E' s + r s * E s + D s ≤ F s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    W t * E t + ∫ s in (0 : ℝ)..t, W s * D s ≤ W 0 * E 0 + ∫ s in (0 : ℝ)..t, W s * F s := by
  have hW_cont : ContinuousOn W (Set.Ici 0) := fun s hs ↦ (hW_deriv s hs).continuousWithinAt
  let G : ℝ → ℝ := fun s ↦ W s * E s + ∫ τ in (0 : ℝ)..s, W τ * (D τ - F τ)
  have hG_deriv : ∀ s ≥ 0,
      HasDerivWithinAt G (W s * (E' s + r s * E s + D s - F s)) (Set.Ici 0) s := fun s hs ↦ by
    convert ((hW_deriv s hs).mul (hE_deriv s hs)).add
      (hasDerivWithinAt_integral_right_Ici_cl (hW_cont.mul (hD_cont.sub hF_cont)) hs) using 1
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    ring
  have hG_le : G t ≤ G 0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun s hs ↦ (hG_deriv s hs.1).continuousWithinAt.mono fun _ h ↦ h.1)
    (fun s hs ↦ (hG_deriv s (interior_subset hs).1).mono fun _ h ↦ (interior_subset h).1)
    (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (hW_nonneg s (interior_subset hs).1)
      (sub_nonpos.mpr (hineq s (interior_subset hs))))
    (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hsplit : ∫ τ in (0 : ℝ)..t, W τ * (D τ - F τ) =
      (∫ τ in (0 : ℝ)..t, W τ * D τ) - ∫ τ in (0 : ℝ)..t, W τ * F τ := by
    have hsub := intervalIntegral.integral_sub
      (intIccCl ht.1 ((hW_cont.mul hD_cont).mono fun _ h ↦ h.1))
      (intIccCl ht.1 ((hW_cont.mul hF_cont).mono fun _ h ↦ h.1))
    dsimp only [Pi.sub_apply, Pi.mul_apply] at hsub
    rw [show (fun τ ↦ W τ * (D τ - F τ)) = fun τ ↦ W τ * D τ - W τ * F τ by ext τ; ring, hsub]
  dsimp only [G] at hG_le
  rw [intervalIntegral.integral_same, add_zero, hsplit] at hG_le
  linarith

private lemma sq_le_half_self_add_cube_cl {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ (1 / 2) * (x + x ^ 3) := by
  nlinarith [sq_nonneg (x - 1)]

private lemma inv_M_pow_four_le_one_cl {M : ℝ} (hM : 1 ≤ M) :
    0 < 1 / M ^ 4 ∧ 1 / M ^ 4 ≤ 1 := by
  have hM_pos : 0 < M := by linarith
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact hM4

namespace LagrangianNSFSol

variable {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ} (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀)

/-! ### 1. Weighted Thermal-Rate Estimate -/

/-- Base coefficient $C_{28,\mathrm{base}}(\mu, \kappa) > 0$ multiplying
$\mathcal{E}_0 + \mathcal{E}_0^3$ in `\eqref{nsf:028}`, independent of $M, T, t$. -/
@[expose] def thetatCubicBaseCoeff (μ κ : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  let A₀ := sol.accelExpBase μ κ
  let Cvx := sol.vxSupCoeff μ
  1 + c₂ * Cvx * A₀ / (2 * c₁) + 2 * c₂ ^ 2 * Cvx ^ 2 * A₀ ^ 2 / c₁ ^ 2 +
    c₂ * Cvx * A₀ ^ 2 / (2 * c₁) + c₂ * Cvx ^ 2 * A₀ ^ 2 / c₁

theorem thetatCubicBaseCoeff_pos (hμ : 0 < μ) (hκ : 0 < κ) :
    0 < sol.thetatCubicBaseCoeff μ κ := by
  dsimp only [thetatCubicBaseCoeff]
  have := sol.nsfDecayRate_pos hμ hκ
  have := sol.nsfSourceConst_pos hμ hκ
  have := sol.accelExpBase_pos μ κ
  have := sol.vxSupCoeff_pos hμ
  positivity

/-- Remainder term $Q_{28}(\mu, \kappa, E) \ge 0$ in `\eqref{nsf:028}`, monotone in
$E \ge 0$ and independent of $M, T, t$. -/
@[expose] def thetatRemainderFactor (μ κ E : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  let E₀ := sol.nsfInitialEnergy
  let G₀ := sol.initialTempGradEnergy
  let A₀ := sol.accelExpBase μ κ
  let Cvx := sol.vxSupCoeff μ
  let V₀ := Cvx * A₀ * E₀
  let R := sol.vxSupRemainder μ κ E
  let Q₂₄ := sol.accelRemainderFactor μ κ E
  let Q₂₇ := sol.thetaRemainderFactor μ κ E
  let B₂₇ := E₀ + (2 * c₂ * Cvx * A₀ / c₁) * E₀ ^ 2
  let B₂₄ := A₀ * E₀
  let B_Θx := G₀ + (c₁ + 1) * E
  let rem₁ := (V₀ * E * Q₂₇ + R * B₂₇ + R * E * Q₂₇) / c₁
  let rem₂ := (V₀ * E * Q₂₄ + R * B₂₄ + R * E * Q₂₄) / c₁
  let rem₃ := (V₀ ^ 2 * E * (4 * c₂ * sol.maxDensity) +
    (2 * V₀ * R + R ^ 2) * E₀ + (2 * V₀ * R + R ^ 2) * E * (4 * c₂ * sol.maxDensity)) / c₁
  let rem₄ := E * ((V₀ + R) * (2 * sol.maxDensity) + B_Θx * (1 + V₀ + R))
  c₂ * (rem₁ + rem₂ + rem₃ + rem₄)

theorem thetatRemainderFactor_nonneg (hμ : 0 < μ) (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ sol.thetatRemainderFactor μ κ E := by
  dsimp only [thetatRemainderFactor]
  have := sol.nsfDecayRate_pos hμ hκ
  have := sol.nsfSourceConst_pos hμ hκ
  have := sol.nsfInitialEnergy_nonneg
  have := sol.initialTempGradEnergy_nonneg
  have := sol.accelExpBase_pos μ κ
  have := sol.vxSupCoeff_pos hμ
  have := sol.vxSupRemainder_nonneg hμ hκ hE
  have := sol.accelRemainderFactor_nonneg hμ hκ hE
  have := sol.thetaRemainderFactor_nonneg hμ hκ hE
  have := sol.maxDensity_pos
  positivity

theorem thetatRemainderFactor_mono (hμ : 0 < μ) (hκ : 0 < κ) {E₁ E₂ : ℝ}
    (hE₁ : 0 ≤ E₁) (hE : E₁ ≤ E₂) :
    sol.thetatRemainderFactor μ κ E₁ ≤ sol.thetatRemainderFactor μ κ E₂ := by
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hG₀ := sol.initialTempGradEnergy_nonneg
  have hA₀ := sol.accelExpBase_pos μ κ
  have hCvx := sol.vxSupCoeff_pos hμ
  have hρ := sol.maxDensity_pos
  have hE₂ : 0 ≤ E₂ := hE₁.trans hE
  have hβ := sol.accelCouplingRate_pos hμ hκ
  have hQ₂₄_mono : sol.accelRemainderFactor μ κ E₁ ≤ sol.accelRemainderFactor μ κ E₂ := by
    rw [accelRemainderFactor_def, accelRemainderFactor_def]
    have hexp : Real.exp (sol.accelCouplingRate μ κ * E₁) ≤
        Real.exp (sol.accelCouplingRate μ κ * E₂) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE hβ.le)
    have hlin : sol.accelCouplingRate μ κ * sol.nsfInitialEnergy +
        2 * sol.nsfSourceConst μ κ *
          ((sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) + 2 * sol.maxDensity) ≤
        sol.accelCouplingRate μ κ * sol.nsfInitialEnergy +
        2 * sol.nsfSourceConst μ κ *
          ((sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂) + 2 * sol.maxDensity) := by
      have h1 : (sol.nsfDecayRate μ κ + 1) * E₁ ≤ (sol.nsfDecayRate μ κ + 1) * E₂ :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      have h2 := mul_le_mul_of_nonneg_left
        (show (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) + 2 * sol.maxDensity ≤
          (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂) + 2 * sol.maxDensity by
          linarith)
        (by positivity : 0 ≤ 2 * sol.nsfSourceConst μ κ)
      linarith
    have hlin1_nn : 0 ≤ sol.accelCouplingRate μ κ * sol.nsfInitialEnergy +
        2 * sol.nsfSourceConst μ κ *
          ((sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) + 2 * sol.maxDensity) := by
      positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hA₀.le) hlin hlin1_nn (by positivity)
  have hR_mono : sol.vxSupRemainder μ κ E₁ ≤ sol.vxSupRemainder μ κ E₂ := by
    rw [vxSupRemainder_def, vxSupRemainder_def]
    have h1 : E₁ * sol.accelRemainderFactor μ κ E₁ ≤ E₂ * sol.accelRemainderFactor μ κ E₂ :=
      mul_le_mul hE hQ₂₄_mono (sol.accelRemainderFactor_nonneg hμ hκ hE₁) hE₂
    have h2 : sol.vxSupCoeff μ * (E₁ * sol.accelRemainderFactor μ κ E₁) ≤
        sol.vxSupCoeff μ * (E₂ * sol.accelRemainderFactor μ κ E₂) :=
      mul_le_mul_of_nonneg_left h1 hCvx.le
    have h3 : sol.vxSupCoeff μ * (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) ≤
        sol.vxSupCoeff μ * (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity)) _) hCvx.le
    linarith
  have hQ₂₇_mono : sol.thetaRemainderFactor μ κ E₁ ≤ sol.thetaRemainderFactor μ κ E₂ := by
    rw [thetaRemainderFactor_def, thetaRemainderFactor_def]
    have h1 := mul_le_mul_of_nonneg_left hR_mono
      (by positivity : 0 ≤ 2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy))
    have h2 : 2 * sol.vxSupRemainder μ κ E₁ ≤ 2 * sol.vxSupRemainder μ κ E₂ := by linarith
    have h3 : (sol.nsfDecayRate μ κ + 1) * E₁ ≤ (sol.nsfDecayRate μ κ + 1) * E₂ :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hc₂.le
  dsimp only [thetatRemainderFactor]
  have hR₁ := sol.vxSupRemainder_nonneg hμ hκ hE₁
  have hR₂ := hR₁.trans hR_mono
  have hQ₂₄₁ := sol.accelRemainderFactor_nonneg hμ hκ hE₁
  have hQ₂₇₁ := sol.thetaRemainderFactor_nonneg hμ hκ hE₁
  have hEQ₂₇ : E₁ * sol.thetaRemainderFactor μ κ E₁ ≤ E₂ * sol.thetaRemainderFactor μ κ E₂ :=
    mul_le_mul hE hQ₂₇_mono hQ₂₇₁ hE₂
  have hEQ₂₄ : E₁ * sol.accelRemainderFactor μ κ E₁ ≤ E₂ * sol.accelRemainderFactor μ κ E₂ :=
    mul_le_mul hE hQ₂₄_mono hQ₂₄₁ hE₂
  have hREQ₂₇ : sol.vxSupRemainder μ κ E₁ * E₁ * sol.thetaRemainderFactor μ κ E₁ ≤
      sol.vxSupRemainder μ κ E₂ * E₂ * sol.thetaRemainderFactor μ κ E₂ :=
    mul_le_mul (mul_le_mul hR_mono hE hE₁ hR₂) hQ₂₇_mono hQ₂₇₁ (mul_nonneg hR₂ hE₂)
  have hREQ₂₄ : sol.vxSupRemainder μ κ E₁ * E₁ * sol.accelRemainderFactor μ κ E₁ ≤
      sol.vxSupRemainder μ κ E₂ * E₂ * sol.accelRemainderFactor μ κ E₂ :=
    mul_le_mul (mul_le_mul hR_mono hE hE₁ hR₂) hQ₂₄_mono hQ₂₄₁ (mul_nonneg hR₂ hE₂)
  have hRsq : sol.vxSupRemainder μ κ E₁ ^ 2 ≤ sol.vxSupRemainder μ κ E₂ ^ 2 :=
    pow_le_pow_left₀ hR₁ hR_mono 2
  have h2VR : 2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
      sol.vxSupRemainder μ κ E₁ + sol.vxSupRemainder μ κ E₁ ^ 2 ≤
      2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
      sol.vxSupRemainder μ κ E₂ + sol.vxSupRemainder μ κ E₂ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hR_mono
      (by positivity : 0 ≤ 2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy))
    linarith
  have hR2E : (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
      sol.vxSupRemainder μ κ E₁ + sol.vxSupRemainder μ κ E₁ ^ 2) * E₁ ≤
      (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
      sol.vxSupRemainder μ κ E₂ + sol.vxSupRemainder μ κ E₂ ^ 2) * E₂ :=
    mul_le_mul h2VR hE hE₁ (by positivity)
  have hBΘ1 : sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁ ≤
      sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂ :=
    add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity)) _
  have hBΘ : (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) *
      (1 + sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
        sol.vxSupRemainder μ κ E₁) ≤
      (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂) *
      (1 + sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
        sol.vxSupRemainder μ κ E₂) :=
    mul_le_mul hBΘ1 (by linarith) (by positivity) (by positivity)
  have hrem1 :
      (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₁ *
          sol.thetaRemainderFactor μ κ E₁ +
        sol.vxSupRemainder μ κ E₁ *
          (sol.nsfInitialEnergy +
            2 * sol.nsfSourceConst μ κ * sol.vxSupCoeff μ * sol.accelExpBase μ κ /
              sol.nsfDecayRate μ κ * sol.nsfInitialEnergy ^ 2) +
        sol.vxSupRemainder μ κ E₁ * E₁ * sol.thetaRemainderFactor μ κ E₁) ≤
      (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₂ *
          sol.thetaRemainderFactor μ κ E₂ +
        sol.vxSupRemainder μ κ E₂ *
          (sol.nsfInitialEnergy +
            2 * sol.nsfSourceConst μ κ * sol.vxSupCoeff μ * sol.accelExpBase μ κ /
              sol.nsfDecayRate μ κ * sol.nsfInitialEnergy ^ 2) +
        sol.vxSupRemainder μ κ E₂ * E₂ * sol.thetaRemainderFactor μ κ E₂) := by
    have m1 : sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₁ *
        sol.thetaRemainderFactor μ κ E₁ ≤
        sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₂ *
        sol.thetaRemainderFactor μ κ E₂ := by
      have := mul_le_mul_of_nonneg_left hEQ₂₇
        (by positivity : 0 ≤ sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy)
      linarith [show sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy *
          (E₁ * sol.thetaRemainderFactor μ κ E₁) =
        sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₁ *
          sol.thetaRemainderFactor μ κ E₁ by ring,
        show sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy *
          (E₂ * sol.thetaRemainderFactor μ κ E₂) =
        sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₂ *
          sol.thetaRemainderFactor μ κ E₂ by ring]
    have m2 := mul_le_mul_of_nonneg_right hR_mono
      (by positivity : 0 ≤ sol.nsfInitialEnergy +
        2 * sol.nsfSourceConst μ κ * sol.vxSupCoeff μ * sol.accelExpBase μ κ /
          sol.nsfDecayRate μ κ * sol.nsfInitialEnergy ^ 2)
    linarith
  have hrem2 :
      (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₁ *
          sol.accelRemainderFactor μ κ E₁ +
        sol.vxSupRemainder μ κ E₁ * (sol.accelExpBase μ κ * sol.nsfInitialEnergy) +
        sol.vxSupRemainder μ κ E₁ * E₁ * sol.accelRemainderFactor μ κ E₁) ≤
      (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₂ *
          sol.accelRemainderFactor μ κ E₂ +
        sol.vxSupRemainder μ κ E₂ * (sol.accelExpBase μ κ * sol.nsfInitialEnergy) +
        sol.vxSupRemainder μ κ E₂ * E₂ * sol.accelRemainderFactor μ κ E₂) := by
    have m1 : sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₁ *
        sol.accelRemainderFactor μ κ E₁ ≤
        sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₂ *
        sol.accelRemainderFactor μ κ E₂ := by
      have := mul_le_mul_of_nonneg_left hEQ₂₄
        (by positivity : 0 ≤ sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy)
      linarith [show sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy *
          (E₁ * sol.accelRemainderFactor μ κ E₁) =
        sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₁ *
          sol.accelRemainderFactor μ κ E₁ by ring,
        show sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy *
          (E₂ * sol.accelRemainderFactor μ κ E₂) =
        sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * E₂ *
          sol.accelRemainderFactor μ κ E₂ by ring]
    have m2 := mul_le_mul_of_nonneg_right hR_mono
      (by positivity : 0 ≤ sol.accelExpBase μ κ * sol.nsfInitialEnergy)
    linarith
  have hrem3 :
      ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) ^ 2 * E₁ *
          (4 * sol.nsfSourceConst μ κ * sol.maxDensity) +
        (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
            sol.vxSupRemainder μ κ E₁ + sol.vxSupRemainder μ κ E₁ ^ 2) * sol.nsfInitialEnergy +
        (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
            sol.vxSupRemainder μ κ E₁ + sol.vxSupRemainder μ κ E₁ ^ 2) * E₁ *
          (4 * sol.nsfSourceConst μ κ * sol.maxDensity)) ≤
      ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) ^ 2 * E₂ *
          (4 * sol.nsfSourceConst μ κ * sol.maxDensity) +
        (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
            sol.vxSupRemainder μ κ E₂ + sol.vxSupRemainder μ κ E₂ ^ 2) * sol.nsfInitialEnergy +
        (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
            sol.vxSupRemainder μ κ E₂ + sol.vxSupRemainder μ κ E₂ ^ 2) * E₂ *
          (4 * sol.nsfSourceConst μ κ * sol.maxDensity)) := by
    have m0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE
        (by positivity : 0 ≤ (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) ^ 2))
      (by positivity : 0 ≤ 4 * sol.nsfSourceConst μ κ * sol.maxDensity)
    have m1 := mul_le_mul_of_nonneg_right h2VR hE₀
    have m2 := mul_le_mul_of_nonneg_right hR2E
      (by positivity : 0 ≤ 4 * sol.nsfSourceConst μ κ * sol.maxDensity)
    linarith
  have hrem4 :
      E₁ * ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
          sol.vxSupRemainder μ κ E₁) * (2 * sol.maxDensity) +
        (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) *
          (1 + sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
            sol.vxSupRemainder μ κ E₁)) ≤
      E₂ * ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
          sol.vxSupRemainder μ κ E₂) * (2 * sol.maxDensity) +
        (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂) *
          (1 + sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
            sol.vxSupRemainder μ κ E₂)) := by
    have m1 := mul_le_mul_of_nonneg_right
      (add_le_add_right hR_mono (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy))
      (by positivity : 0 ≤ 2 * sol.maxDensity)
    exact mul_le_mul hE (add_le_add m1 hBΘ) (by positivity) hE₂
  apply mul_le_mul_of_nonneg_left _ hc₂.le
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact div_le_div_of_nonneg_right hrem1 hc₁.le
      · exact div_le_div_of_nonneg_right hrem2 hc₁.le
    · exact div_le_div_of_nonneg_right hrem3 hc₁.le
  · exact hrem4

/-- **Weighted temperature-rate energy bound**: under `AprioriTempBound T`,
zero initial momentum, and $M \ge 1$, for all $t \in [0, T]$,
$$e^{\mathfrak{c}_1 t}\int_{-1}^1 \rho_0 \Theta_t(t)^2\,dx +
\mathfrak{c}_1 \int_0^t e^{\mathfrak{c}_1 s}\int_{-1}^1 \Theta_{xt}(s)^2\,dx\,ds \le
C_{28,\mathrm{base}}(\mu, \kappa)\,(\mathcal{E}_0 + \mathcal{E}_0^3) +
\frac{1}{M^4}\,Q_{28}(\mu, \kappa, \mathcal{E}(t)).$$ -/
theorem nsf_thetat_energy_bound (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let c₁ := sol.nsfDecayRate μ κ
    let E₀ := sol.nsfInitialEnergy
    let E := sol.nsfTotalEnergy μ κ t
    Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
      c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2 ≤
    sol.thetatCubicBaseCoeff μ κ * (E₀ + E₀ ^ 3) +
      (1 / M ^ 4) * sol.thetatRemainderFactor μ κ E := by
  intro c₁ E₀ E
  let c₂ := sol.nsfSourceConst μ κ
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hG₀ := sol.initialTempGradEnergy_nonneg
  have hE_nn : 0 ≤ E := sol.nsfTotalEnergy_nonneg μ κ ht.1
  have hCvx := sol.vxSupCoeff_pos hμ
  have hA₀ := sol.accelExpBase_pos μ κ
  have hρ := sol.maxDensity_pos
  obtain ⟨_, _⟩ := inv_M_pow_four_le_one_cl hM
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hvx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_cl (g := fun x s ↦ sol.vx x s ^ 2) (sol.vx_cont.pow 2)
  have hvxt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_cl (g := fun x s ↦ sol.vxt x s ^ 2) (sol.vxt_cont.pow 2)
  have hΘx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_cl (g := fun x s ↦ sol.Θx x s ^ 2) (sol.Θx_cont.pow 2)
  have hΘt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_cl (hρ_prod.mul (sol.Θt_cont.pow 2))
  have hvt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_cl (hρ_prod.mul (sol.vt_cont.pow 2))
  have hV_cont : ContinuousOn (fun s ↦ sol.vxSupBound μ M s) (Set.Ici 0) :=
    continuousOn_const.mul (hvt2_cont.add (continuousOn_const.mul hΘx2_cont))
  let F1 : ℝ → ℝ := fun s ↦
    sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
    sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
    sol.vxSupBound μ M s ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)
  let F2 : ℝ → ℝ := fun s ↦
    sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
    (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) *
      ((∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
        sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))
  let W : ℝ → ℝ := fun s ↦ Real.exp (c₁ * s)
  let D : ℝ → ℝ := fun s ↦ c₁ * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2
  let F : ℝ → ℝ := fun s ↦ c₂ * F1 s + (c₂ / M ^ 4) * F2 s
  have hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (c₁ * W s) (Set.Ici 0) s := by
    intro s _; simpa [W, mul_comm] using (((hasDerivAt_id s).const_mul c₁).exp).hasDerivWithinAt
  have hE_deriv : ∀ s ≥ 0,
      HasDerivWithinAt (fun r ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x r ^ 2)
        (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x s * sol.Θtt x s)) (Set.Ici 0) s := by
    intro s hs
    convert hasDerivWithinAt_cl_Icc
      (G := fun x r ↦ ρ₀ x * sol.Θt x r ^ 2)
      (Gt := fun x r ↦ 2 * (ρ₀ x * (sol.Θt x r * sol.Θtt x r)))
      (hρ_prod.mul (sol.Θt_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.Θt_cont.mul sol.Θtt_cont)))
      (fun x hx r hr ↦ by
        convert ((sol.hasDerivWithinAt_Θt_t hx hr).pow 2).const_mul (ρ₀ x) using 1
        ring) hs using 1
    rw [intervalIntegral.integral_const_mul]
  have hF1_cont : ContinuousOn F1 (Set.Ici 0) :=
    ((hV_cont.mul hΘx2_cont).add (hV_cont.mul hvxt2_cont)).add ((hV_cont.pow 2).mul hvx2_cont)
  have hF2_cont : ContinuousOn F2 (Set.Ici 0) :=
    (hV_cont.mul hΘt2_cont).add (hΘx2_cont.mul (hvxt2_cont.add (hV_cont.mul hvx2_cont)))
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    continuousOn_const.mul
      (contOn_space_integral_cl (g := fun x s ↦ sol.Θxt x s ^ 2) (sol.Θxt_cont.pow 2))
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    (continuousOn_const.mul hF1_cont).add (continuousOn_const.mul hF2_cont)
  have hgron := antitone_gronwall_cl
    (E := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2)
    (E' := fun s ↦ 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x s * sol.Θtt x s))
    (r := fun _ ↦ c₁) (W := W) (D := D) (F := F) hE_deriv hW_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hD_cont hF_cont ?_ ht
  · have hW0 : W 0 = 1 := by simp [W]
    have hE0_Θt : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x 0 ^ 2) = sol.initialTempDerivEnergy := rfl
    rw [hW0, one_mul, hE0_Θt] at hgron
    have hD_int : ∫ s in (0 : ℝ)..t, W s * D s =
        c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro s _; dsimp only [W, D]; ring
    have hW_cont : ContinuousOn W (Set.Ici 0) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hWF1_int : IntervalIntegrable (fun s ↦ W s * (c₂ * F1 s)) volume 0 t :=
      intIccCl ht.1 ((hW_cont.mul (continuousOn_const.mul hF1_cont)).mono
        fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
    have hWF2_int : IntervalIntegrable (fun s ↦ W s * ((c₂ / M ^ 4) * F2 s)) volume 0 t :=
      intIccCl ht.1 ((hW_cont.mul (continuousOn_const.mul hF2_cont)).mono
        fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
    have hF_split : ∫ s in (0 : ℝ)..t, W s * F s =
        c₂ * (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * F1 s) +
        (c₂ / M ^ 4) * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * F2 s := by
      have heq : (fun s ↦ W s * F s) = fun s ↦ W s * (c₂ * F1 s) + W s * ((c₂ / M ^ 4) * F2 s) := by
        ext s; dsimp only [F]; ring
      rw [heq, intervalIntegral.integral_add hWF1_int hWF2_int,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      · apply intervalIntegral.integral_congr; intro s _; dsimp only [W]; ring
      · apply intervalIntegral.integral_congr; intro s _; dsimp only [W]; ring
    rw [hD_int, hF_split] at hgron
    have hF1_int_bd := sol.thetat_F1_integral_bound hμ hκ hM hmom hap ht
    have hF2_int_bd := sol.thetat_F2_integral_bound hμ hκ hM hmom hap ht
    have hE0_le : sol.initialTempDerivEnergy ≤ E₀ := by
      have heq : E₀ = sol.initialKineticEnergy + sol.initialAccelEnergy +
          sol.initialThermalSqEnergy + sol.initialTempDerivEnergy :=
        nsfInitialEnergy_def sol
      have := sol.initialKineticEnergy_nonneg
      have := sol.initialAccelEnergy_nonneg
      have := sol.initialThermalSqEnergy_nonneg
      linarith
    have hsq_E₀ := sq_le_half_self_add_cube_cl hE₀
    have hbase_bd :
        sol.initialTempDerivEnergy +
          c₂ * ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) *
              (E₀ + (2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * E₀ ^ 2) / c₁ +
            (sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) *
              (sol.accelExpBase μ κ * E₀) / c₁ +
            (sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) ^ 2 * E₀ / c₁) ≤
        sol.thetatCubicBaseCoeff μ κ * (E₀ + E₀ ^ 3) := by
      have hexp :
          c₂ * ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) *
              (E₀ + (2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * E₀ ^ 2) / c₁ +
            (sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) *
              (sol.accelExpBase μ κ * E₀) / c₁ +
            (sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) ^ 2 * E₀ / c₁) =
          (c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁ +
            c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ ^ 2 / c₁) * E₀ ^ 2 +
            (2 * c₂ ^ 2 * sol.vxSupCoeff μ ^ 2 * sol.accelExpBase μ κ ^ 2 / c₁ ^ 2 +
              c₂ * sol.vxSupCoeff μ ^ 2 * sol.accelExpBase μ κ ^ 2 / c₁) * E₀ ^ 3 := by
        dsimp only [c₁, c₂]
        have hc₁_ne : sol.nsfDecayRate μ κ ≠ 0 := hc₁.ne'
        field_simp
        ring
      have hcoef_nn : 0 ≤ c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁ +
          c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ ^ 2 / c₁ := by positivity
      have hm_sq := mul_le_mul_of_nonneg_left hsq_E₀ hcoef_nn
      have hE3_le : E₀ ^ 3 ≤ E₀ + E₀ ^ 3 := by linarith
      have hm_cu := mul_le_mul_of_nonneg_left hE3_le
        (by positivity : 0 ≤ 2 * c₂ ^ 2 * sol.vxSupCoeff μ ^ 2 * sol.accelExpBase μ κ ^ 2 / c₁ ^ 2 +
          c₂ * sol.vxSupCoeff μ ^ 2 * sol.accelExpBase μ κ ^ 2 / c₁)
      have hdef : sol.thetatCubicBaseCoeff μ κ * (E₀ + E₀ ^ 3) =
          1 * (E₀ + E₀ ^ 3) +
          (c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁ +
            c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ ^ 2 / c₁) * ((1 / 2) * (E₀ + E₀ ^ 3)) +
          (2 * c₂ ^ 2 * sol.vxSupCoeff μ ^ 2 * sol.accelExpBase μ κ ^ 2 / c₁ ^ 2 +
            c₂ * sol.vxSupCoeff μ ^ 2 * sol.accelExpBase μ κ ^ 2 / c₁) * (E₀ + E₀ ^ 3) := by
        dsimp only [thetatCubicBaseCoeff, c₁, c₂]
        ring
      have hE₀_le : E₀ ≤ E₀ + E₀ ^ 3 := by linarith [pow_nonneg hE₀ 3]
      linarith
    have hrem_bd :
        c₂ * ((1 / M ^ 4) *
          (((sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) * E * sol.thetaRemainderFactor μ κ E +
            sol.vxSupRemainder μ κ E *
              (E₀ + (2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * E₀ ^ 2) +
            sol.vxSupRemainder μ κ E * E * sol.thetaRemainderFactor μ κ E) / c₁ +
           ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) * E * sol.accelRemainderFactor μ κ E +
            sol.vxSupRemainder μ κ E * (sol.accelExpBase μ κ * E₀) +
            sol.vxSupRemainder μ κ E * E * sol.accelRemainderFactor μ κ E) / c₁ +
           ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) ^ 2 * E * (4 * c₂ * sol.maxDensity) +
             (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) * sol.vxSupRemainder μ κ E +
               sol.vxSupRemainder μ κ E ^ 2) * E₀ +
             (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀) * sol.vxSupRemainder μ κ E +
               sol.vxSupRemainder μ κ E ^ 2) * E * (4 * c₂ * sol.maxDensity)) / c₁)) +
        (c₂ / M ^ 4) * (E *
          ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀ + sol.vxSupRemainder μ κ E) *
            (2 * sol.maxDensity) +
           (sol.initialTempGradEnergy + (c₁ + 1) * E) *
            (1 + sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀ + sol.vxSupRemainder μ κ E))) =
        (1 / M ^ 4) * sol.thetatRemainderFactor μ κ E := by
      dsimp only [thetatRemainderFactor, c₁, c₂]
      ring
    have hm1 := mul_le_mul_of_nonneg_left hF1_int_bd hc₂.le
    have hm2 := mul_le_mul_of_nonneg_left hF2_int_bd (by positivity : 0 ≤ c₂ / M ^ 4)
    dsimp only [W, F1, F2] at hgron
    linarith
  · intro s hs
    have hdiff := (sol.thetat_l2_diff_ineq hμ hκ hap hs).2
    have hE_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hD_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have h1 : c₁ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) ≤
        sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) :=
      mul_le_mul_of_nonneg_right (sol.nsfDecayRate_le_tempDecayRate μ κ) hE_nn
    have h2 : c₁ * (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2) ≤
        sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2) :=
      mul_le_mul_of_nonneg_right (sol.nsfDecayRate_le_tempDecayRate μ κ) hD_nn
    have hF1_nn : 0 ≤ F1 s := by
      dsimp only [F1]
      have := sol.vxSupBound_nonneg hμ s
      have h_a : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have h_b : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have h_c : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      positivity
    have hF2_nn : 0 ≤ F2 s := by
      dsimp only [F2]
      have := sol.vxSupBound_nonneg hμ s
      have h_a : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
      have h_b : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have h_c : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have h_d : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      positivity
    have h3 : sol.thetatSourceConst μ κ * F1 s ≤ c₂ * F1 s :=
      mul_le_mul_of_nonneg_right (sol.thetatSourceConst_le_nsfSourceConst μ κ) hF1_nn
    have h4 : (sol.thetatSourceConst μ κ / M ^ 4) * F2 s ≤ (c₂ / M ^ 4) * F2 s :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sol.thetatSourceConst_le_nsfSourceConst μ κ) (by positivity))
        hF2_nn
    dsimp only [D, F, F1, F2]
    linarith

/-! ### 2. Master Nonlinear Energy Inequality (`\label{nsf:029}`–`\label{nsf:032}`) -/

/-- Master base constant $C_{\mathrm{master}}(\mu, \kappa) > 0$ multiplying
$\mathcal{E}_0 + \mathcal{E}_0^3$ in `\eqref{nsf:029}`, independent of $M, T, t$. -/
@[expose] def nsfMasterBaseCoeff (μ κ : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  let A₀ := sol.accelExpBase μ κ
  let Cvx := sol.vxSupCoeff μ
  (2 + A₀ + c₂ * Cvx * A₀ / c₁ + sol.thetatCubicBaseCoeff μ κ) / min 1 c₁

theorem nsfMasterBaseCoeff_pos (hμ : 0 < μ) (hκ : 0 < κ) :
    0 < sol.nsfMasterBaseCoeff μ κ := by
  dsimp only [nsfMasterBaseCoeff]
  have := sol.nsfDecayRate_pos hμ hκ
  have := sol.nsfSourceConst_pos hμ hκ
  have := sol.accelExpBase_pos μ κ
  have := sol.vxSupCoeff_pos hμ
  have := sol.thetatCubicBaseCoeff_pos hμ hκ
  have hmin : 0 < min 1 (sol.nsfDecayRate μ κ) := lt_min zero_lt_one ‹_›
  positivity

/-- Master remainder term $Q_{\mathrm{master}}(\mu, \kappa, E) \ge 0$ in `\eqref{nsf:029}`,
monotone in $E \ge 0$ and independent of $M, T, t$. -/
@[expose] def nsfMasterRemainder (μ κ E : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  (4 * c₂ * sol.maxDensity * E + E * sol.accelRemainderFactor μ κ E +
    E * sol.thetaRemainderFactor μ κ E + sol.thetatRemainderFactor μ κ E) / min 1 c₁

theorem nsfMasterRemainder_nonneg (hμ : 0 < μ) (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ sol.nsfMasterRemainder μ κ E := by
  dsimp only [nsfMasterRemainder]
  have := sol.nsfDecayRate_pos hμ hκ
  have := sol.nsfSourceConst_pos hμ hκ
  have := sol.maxDensity_pos
  have := sol.accelRemainderFactor_nonneg hμ hκ hE
  have := sol.thetaRemainderFactor_nonneg hμ hκ hE
  have := sol.thetatRemainderFactor_nonneg hμ hκ hE
  have hmin : 0 < min 1 (sol.nsfDecayRate μ κ) := lt_min zero_lt_one ‹_›
  positivity

theorem nsfMasterRemainder_mono (hμ : 0 < μ) (hκ : 0 < κ) {E₁ E₂ : ℝ}
    (hE₁ : 0 ≤ E₁) (hE : E₁ ≤ E₂) :
    sol.nsfMasterRemainder μ κ E₁ ≤ sol.nsfMasterRemainder μ κ E₂ := by
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hβ := sol.accelCouplingRate_pos hμ hκ
  have hA₀ := sol.accelExpBase_pos μ κ
  have hCvx := sol.vxSupCoeff_pos hμ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hG₀ := sol.initialTempGradEnergy_nonneg
  have hρ := sol.maxDensity_pos
  have hE₂ : 0 ≤ E₂ := hE₁.trans hE
  have hQ₂₄_mono : sol.accelRemainderFactor μ κ E₁ ≤ sol.accelRemainderFactor μ κ E₂ := by
    rw [accelRemainderFactor_def, accelRemainderFactor_def]
    have hexp : Real.exp (sol.accelCouplingRate μ κ * E₁) ≤
        Real.exp (sol.accelCouplingRate μ κ * E₂) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE hβ.le)
    have hlin : sol.accelCouplingRate μ κ * sol.nsfInitialEnergy +
        2 * sol.nsfSourceConst μ κ *
          ((sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) + 2 * sol.maxDensity) ≤
        sol.accelCouplingRate μ κ * sol.nsfInitialEnergy +
        2 * sol.nsfSourceConst μ κ *
          ((sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂) + 2 * sol.maxDensity) := by
      have h1 : (sol.nsfDecayRate μ κ + 1) * E₁ ≤ (sol.nsfDecayRate μ κ + 1) * E₂ :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      have h2 := mul_le_mul_of_nonneg_left
        (show (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) + 2 * sol.maxDensity ≤
          (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂) + 2 * sol.maxDensity by
          linarith)
        (by positivity : 0 ≤ 2 * sol.nsfSourceConst μ κ)
      linarith
    have hlin1_nn : 0 ≤ sol.accelCouplingRate μ κ * sol.nsfInitialEnergy +
        2 * sol.nsfSourceConst μ κ *
          ((sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) + 2 * sol.maxDensity) := by
      positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hA₀.le) hlin hlin1_nn (by positivity)
  have hR_mono : sol.vxSupRemainder μ κ E₁ ≤ sol.vxSupRemainder μ κ E₂ := by
    rw [vxSupRemainder_def, vxSupRemainder_def]
    have h1 : E₁ * sol.accelRemainderFactor μ κ E₁ ≤ E₂ * sol.accelRemainderFactor μ κ E₂ :=
      mul_le_mul hE hQ₂₄_mono (sol.accelRemainderFactor_nonneg hμ hκ hE₁) hE₂
    have h2 : sol.vxSupCoeff μ * (E₁ * sol.accelRemainderFactor μ κ E₁) ≤
        sol.vxSupCoeff μ * (E₂ * sol.accelRemainderFactor μ κ E₂) :=
      mul_le_mul_of_nonneg_left h1 hCvx.le
    have h3 : sol.vxSupCoeff μ * (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₁) ≤
        sol.vxSupCoeff μ * (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E₂) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity)) _) hCvx.le
    linarith
  have hQ₂₇_mono : sol.thetaRemainderFactor μ κ E₁ ≤ sol.thetaRemainderFactor μ κ E₂ := by
    rw [thetaRemainderFactor_def, thetaRemainderFactor_def]
    have h1 := mul_le_mul_of_nonneg_left hR_mono
      (by positivity : 0 ≤ 2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy))
    have h2 : 2 * sol.vxSupRemainder μ κ E₁ ≤ 2 * sol.vxSupRemainder μ κ E₂ := by linarith
    have h3 : (sol.nsfDecayRate μ κ + 1) * E₁ ≤ (sol.nsfDecayRate μ κ + 1) * E₂ :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hc₂.le
  have hQ₂₈_mono := sol.thetatRemainderFactor_mono hμ hκ hE₁ hE
  have hEQ₂₄ : E₁ * sol.accelRemainderFactor μ κ E₁ ≤ E₂ * sol.accelRemainderFactor μ κ E₂ :=
    mul_le_mul hE hQ₂₄_mono (sol.accelRemainderFactor_nonneg hμ hκ hE₁) hE₂
  have hEQ₂₇ : E₁ * sol.thetaRemainderFactor μ κ E₁ ≤ E₂ * sol.thetaRemainderFactor μ κ E₂ :=
    mul_le_mul hE hQ₂₇_mono (sol.thetaRemainderFactor_nonneg hμ hκ hE₁) hE₂
  have hE_dens := mul_le_mul_of_nonneg_left hE
    (by positivity : 0 ≤ 4 * sol.nsfSourceConst μ κ * sol.maxDensity)
  dsimp only [nsfMasterRemainder]
  have hmin : 0 < min 1 (sol.nsfDecayRate μ κ) := lt_min zero_lt_one hc₁
  exact div_le_div_of_nonneg_right (by linarith) hmin.le

/-- **Master nonlinear energy inequality**: under `AprioriTempBound T`,
zero initial momentum, and $M \ge 1$, for all $t \in [0, T]$,
$$\mathcal{E}(t) \le C_{\mathrm{master}}(\mu, \kappa)\,(\mathcal{E}_0 + \mathcal{E}_0^3) +
\frac{1}{M^4}\,Q_{\mathrm{master}}(\mu, \kappa, \mathcal{E}(t)).$$ -/
theorem nsf_master_energy_ineq (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let E₀ := sol.nsfInitialEnergy
    let E := sol.nsfTotalEnergy μ κ t
    E ≤ sol.nsfMasterBaseCoeff μ κ * (E₀ + E₀ ^ 3) +
      (1 / M ^ 4) * sol.nsfMasterRemainder μ κ E := by
  intro E₀ E
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hA₀ := sol.accelExpBase_pos μ κ
  have hCvx := sol.vxSupCoeff_pos hμ
  have hmin : 0 < min 1 c₁ := lt_min zero_lt_one hc₁
  have h1 := sol.nsf_velocity_energy_bound hμ hκ hmom hap ht.1 le_rfl ht.2
  have h2 := sol.nsf_accel_energy_bound hμ hκ hM hmom hap ht.1 le_rfl ht.2
  have h3 := sol.nsf_theta_energy_bound hμ hκ hM hmom hap ht
  have h4 := sol.nsf_thetat_energy_bound hμ hκ hM hmom hap ht
  have hE_le_lhs : min 1 c₁ * E ≤
      (Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
        c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) +
      (Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
        c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
      (Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2) +
        c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
      (Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
        c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2) := by
    have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
      sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have hW_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (c₁ * s)) (Set.Ici 0) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hsplit_v :
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2))) =
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) +
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) := by
      have heq : (fun s ↦ Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2))) =
          fun s ↦ (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) +
            (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) := by ext s; ring
      have hadd := intervalIntegral.integral_add
        (intIccCl ht.1 ((hW_cont.mul
          (contOn_space_integral_cl (g := fun x s ↦ sol.vx x s ^ 2) (sol.vx_cont.pow 2))).mono
          fun _ h ↦ h.1))
        (intIccCl ht.1 ((hW_cont.mul
          (contOn_space_integral_cl (g := fun x s ↦ sol.vxt x s ^ 2) (sol.vxt_cont.pow 2))).mono
          fun _ h ↦ h.1))
      dsimp only [Pi.add_apply, Pi.mul_apply] at hadd
      rw [heq, hadd]
    have hsplit_Θ :
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2))) =
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2) := by
      have heq : (fun s ↦ Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2))) =
          fun s ↦ (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
            (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2) := by ext s; ring
      have hadd := intervalIntegral.integral_add
        (intIccCl ht.1 ((hW_cont.mul
          (contOn_space_integral_cl (g := fun x s ↦ sol.Θx x s ^ 2) (sol.Θx_cont.pow 2))).mono
          fun _ h ↦ h.1))
        (intIccCl ht.1 ((hW_cont.mul
          (contOn_space_integral_cl (g := fun x s ↦ sol.Θxt x s ^ 2) (sol.Θxt_cont.pow 2))).mono
          fun _ h ↦ h.1))
      dsimp only [Pi.add_apply, Pi.mul_apply] at hadd
      rw [heq, hadd]
    have m_le1 : min 1 c₁ ≤ 1 := min_le_left _ _
    have m_lec₁ : min 1 c₁ ≤ c₁ := min_le_right _ _
    have p1 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have p2 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have p4 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    have p6 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    have p7 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    have p8 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    dsimp only [E]
    rw [nsfTotalEnergy_def]
    dsimp only [c₁] at hsplit_v hsplit_Θ ⊢
    rw [hsplit_v, hsplit_Θ]
    nlinarith
  have hsq_E₀ := sq_le_half_self_add_cube_cl hE₀
  have hE₀_le : E₀ ≤ E₀ + E₀ ^ 3 := by linarith [pow_nonneg hE₀ 3]
  have hE₀2_le : E₀ ^ 2 ≤ E₀ + E₀ ^ 3 := by linarith
  have hbase :
      E₀ + (sol.accelExpBase μ κ * E₀) +
        (E₀ + (2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * E₀ ^ 2) +
        sol.thetatCubicBaseCoeff μ κ * (E₀ + E₀ ^ 3) ≤
      (sol.nsfMasterBaseCoeff μ κ * min 1 c₁) * (E₀ + E₀ ^ 3) := by
    have hdef : sol.nsfMasterBaseCoeff μ κ * min 1 c₁ =
        2 + sol.accelExpBase μ κ +
          c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁ +
          sol.thetatCubicBaseCoeff μ κ := by
      dsimp only [nsfMasterBaseCoeff, c₁, c₂]
      field_simp
    rw [hdef]
    have hquad : (2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * E₀ ^ 2 ≤
        (c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * (E₀ + E₀ ^ 3) := by
      have hm := mul_le_mul_of_nonneg_left hsq_E₀
        (by positivity : 0 ≤ 2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁)
      linarith [show (2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) *
          ((1 / 2) * (E₀ + E₀ ^ 3)) =
        (c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * (E₀ + E₀ ^ 3) by ring]
    nlinarith
  have hrem :
      (4 * c₂ * sol.maxDensity / M ^ 4) * E +
      (1 / M ^ 4) * (E * sol.accelRemainderFactor μ κ E) +
      (1 / M ^ 4) * (E * sol.thetaRemainderFactor μ κ E) +
      (1 / M ^ 4) * sol.thetatRemainderFactor μ κ E =
      (1 / M ^ 4) * (sol.nsfMasterRemainder μ κ E * min 1 c₁) := by
    have hdef : sol.nsfMasterRemainder μ κ E * min 1 c₁ =
        4 * c₂ * sol.maxDensity * E + E * sol.accelRemainderFactor μ κ E +
          E * sol.thetaRemainderFactor μ κ E + sol.thetatRemainderFactor μ κ E := by
      dsimp only [nsfMasterRemainder, c₁, c₂]
      field_simp
    rw [hdef]
    ring
  have htot : min 1 c₁ * E ≤
      (sol.nsfMasterBaseCoeff μ κ * min 1 c₁) * (E₀ + E₀ ^ 3) +
        (1 / M ^ 4) * (sol.nsfMasterRemainder μ κ E * min 1 c₁) := by
    dsimp only [E₀, E, c₁, c₂] at h1 h2 h3 h4 hE_le_lhs hbase hrem ⊢
    linarith
  have htot2 : min 1 c₁ * E ≤
      min 1 c₁ * (sol.nsfMasterBaseCoeff μ κ * (E₀ + E₀ ^ 3) +
        (1 / M ^ 4) * sol.nsfMasterRemainder μ κ E) := by
    linarith [show min 1 c₁ *
        (sol.nsfMasterBaseCoeff μ κ * (E₀ + E₀ ^ 3) +
          (1 / M ^ 4) * sol.nsfMasterRemainder μ κ E) =
        (sol.nsfMasterBaseCoeff μ κ * min 1 c₁) * (E₀ + E₀ ^ 3) +
          (1 / M ^ 4) * (sol.nsfMasterRemainder μ κ E * min 1 c₁) by ring]
  exact le_of_mul_le_mul_left htot2 hmin

/-- Factorized thermal-rate remainder coefficient $Q_{28,\mathrm{fac}}(\mu, \kappa, E) \ge 0$
such that $Q_{28}(\mu, \kappa, B) \le B\,Q_{28,\mathrm{fac}}(\mu, \kappa, B)$ whenever
$\mathcal{E}_0 \le B$ and $0 \le B$. -/
@[expose] def thetatRemainderFactorCoeff (μ κ E : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  let E₀ := sol.nsfInitialEnergy
  let G₀ := sol.initialTempGradEnergy
  let A₀ := sol.accelExpBase μ κ
  let Cvx := sol.vxSupCoeff μ
  let V₀ := Cvx * A₀ * E₀
  let R := sol.vxSupRemainder μ κ E
  let Q₂₄ := sol.accelRemainderFactor μ κ E
  let Q₂₇ := sol.thetaRemainderFactor μ κ E
  let B₂₇' := 1 + (2 * c₂ * Cvx * A₀ / c₁) * E₀
  let B_Θx := G₀ + (c₁ + 1) * E
  let rem₁ := (V₀ * Q₂₇ + R * B₂₇' + R * Q₂₇) / c₁
  let rem₂ := (V₀ * Q₂₄ + R * A₀ + R * Q₂₄) / c₁
  let rem₃ := (V₀ ^ 2 * (4 * c₂ * sol.maxDensity) +
    (2 * V₀ * R + R ^ 2) + (2 * V₀ * R + R ^ 2) * (4 * c₂ * sol.maxDensity)) / c₁
  let rem₄ := (V₀ + R) * (2 * sol.maxDensity) + B_Θx * (1 + V₀ + R)
  c₂ * (rem₁ + rem₂ + rem₃ + rem₄)

/-- Factorized master remainder coefficient $Q_{\mathrm{fac}}(\mu, \kappa, E) \ge 0$ in
`\eqref{nsf:029}` such that $Q_{\mathrm{master}}(\mu, \kappa, B) \le
B\,Q_{\mathrm{fac}}(\mu, \kappa, B)$ whenever $\mathcal{E}_0 \le B$ and $0 \le B$. -/
@[expose] def nsfMasterRemainderFactor (μ κ E : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  (4 * c₂ * sol.maxDensity + sol.accelRemainderFactor μ κ E +
    sol.thetaRemainderFactor μ κ E + sol.thetatRemainderFactorCoeff μ κ E) / min 1 c₁

theorem nsfMasterRemainderFactor_nonneg (hμ : 0 < μ) (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ sol.nsfMasterRemainderFactor μ κ E := by
  dsimp only [nsfMasterRemainderFactor, thetatRemainderFactorCoeff]
  have := sol.nsfDecayRate_pos hμ hκ
  have := sol.nsfSourceConst_pos hμ hκ
  have := sol.nsfInitialEnergy_nonneg
  have := sol.initialTempGradEnergy_nonneg
  have := sol.accelExpBase_pos μ κ
  have := sol.vxSupCoeff_pos hμ
  have := sol.vxSupRemainder_nonneg hμ hκ hE
  have := sol.accelRemainderFactor_nonneg hμ hκ hE
  have := sol.thetaRemainderFactor_nonneg hμ hκ hE
  have := sol.maxDensity_pos
  have hmin : 0 < min 1 (sol.nsfDecayRate μ κ) := lt_min zero_lt_one ‹_›
  positivity

theorem nsfMasterRemainder_le_mul_factor (hμ : 0 < μ) (hκ : 0 < κ) {B : ℝ}
    (hE₀_le : sol.nsfInitialEnergy ≤ B) :
    sol.nsfMasterRemainder μ κ B ≤ B * sol.nsfMasterRemainderFactor μ κ B := by
  have hB : 0 ≤ B := sol.nsfInitialEnergy_nonneg.trans hE₀_le
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hA₀ := sol.accelExpBase_pos μ κ
  have hCvx := sol.vxSupCoeff_pos hμ
  have hR := sol.vxSupRemainder_nonneg hμ hκ hB
  have hmin : 0 < min 1 (sol.nsfDecayRate μ κ) := lt_min zero_lt_one hc₁
  have hQ28 : sol.thetatRemainderFactor μ κ B ≤ B * sol.thetatRemainderFactorCoeff μ κ B := by
    dsimp only [thetatRemainderFactor, thetatRemainderFactorCoeff]
    have hB27_nn : 0 ≤ 1 + (2 * sol.nsfSourceConst μ κ * sol.vxSupCoeff μ *
        sol.accelExpBase μ κ / sol.nsfDecayRate μ κ) * sol.nsfInitialEnergy := by positivity
    have ht1 : sol.vxSupRemainder μ κ B *
        (sol.nsfInitialEnergy + (2 * sol.nsfSourceConst μ κ * sol.vxSupCoeff μ *
          sol.accelExpBase μ κ / sol.nsfDecayRate μ κ) * sol.nsfInitialEnergy ^ 2) ≤
        sol.vxSupRemainder μ κ B *
          (B * (1 + (2 * sol.nsfSourceConst μ κ * sol.vxSupCoeff μ *
            sol.accelExpBase μ κ / sol.nsfDecayRate μ κ) * sol.nsfInitialEnergy)) := by
      have heq : sol.nsfInitialEnergy + (2 * sol.nsfSourceConst μ κ * sol.vxSupCoeff μ *
          sol.accelExpBase μ κ / sol.nsfDecayRate μ κ) * sol.nsfInitialEnergy ^ 2 =
          sol.nsfInitialEnergy * (1 + (2 * sol.nsfSourceConst μ κ * sol.vxSupCoeff μ *
            sol.accelExpBase μ κ / sol.nsfDecayRate μ κ) * sol.nsfInitialEnergy) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE₀_le hB27_nn) hR
    have ht2 : sol.vxSupRemainder μ κ B * (sol.accelExpBase μ κ * sol.nsfInitialEnergy) ≤
        sol.vxSupRemainder μ κ B * (B * sol.accelExpBase μ κ) := by
      rw [mul_comm (sol.accelExpBase μ κ) sol.nsfInitialEnergy]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE₀_le hA₀.le) hR
    have ht3 : (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
          sol.vxSupRemainder μ κ B + sol.vxSupRemainder μ κ B ^ 2) * sol.nsfInitialEnergy ≤
        (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
          sol.vxSupRemainder μ κ B + sol.vxSupRemainder μ κ B ^ 2) * B :=
      mul_le_mul_of_nonneg_left hE₀_le (by positivity)
    have hsum1 := div_le_div_of_nonneg_right
      (show sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * B *
            sol.thetaRemainderFactor μ κ B +
          sol.vxSupRemainder μ κ B * (sol.nsfInitialEnergy + (2 * sol.nsfSourceConst μ κ *
            sol.vxSupCoeff μ * sol.accelExpBase μ κ / sol.nsfDecayRate μ κ) *
              sol.nsfInitialEnergy ^ 2) +
          sol.vxSupRemainder μ κ B * B * sol.thetaRemainderFactor μ κ B ≤
        B * ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy *
            sol.thetaRemainderFactor μ κ B +
          sol.vxSupRemainder μ κ B * (1 + (2 * sol.nsfSourceConst μ κ *
            sol.vxSupCoeff μ * sol.accelExpBase μ κ / sol.nsfDecayRate μ κ) *
              sol.nsfInitialEnergy) +
          sol.vxSupRemainder μ κ B * sol.thetaRemainderFactor μ κ B)) by linarith) hc₁.le
    have hsum2 := div_le_div_of_nonneg_right
      (show sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy * B *
            sol.accelRemainderFactor μ κ B +
          sol.vxSupRemainder μ κ B * (sol.accelExpBase μ κ * sol.nsfInitialEnergy) +
          sol.vxSupRemainder μ κ B * B * sol.accelRemainderFactor μ κ B ≤
        B * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy *
            sol.accelRemainderFactor μ κ B +
          sol.vxSupRemainder μ κ B * sol.accelExpBase μ κ +
          sol.vxSupRemainder μ κ B * sol.accelRemainderFactor μ κ B) by linarith) hc₁.le
    have hsum3 := div_le_div_of_nonneg_right
      (show (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) ^ 2 * B *
            (4 * sol.nsfSourceConst μ κ * sol.maxDensity) +
          (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
            sol.vxSupRemainder μ κ B + sol.vxSupRemainder μ κ B ^ 2) * sol.nsfInitialEnergy +
          (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
            sol.vxSupRemainder μ κ B + sol.vxSupRemainder μ κ B ^ 2) * B *
            (4 * sol.nsfSourceConst μ κ * sol.maxDensity) ≤
        B * ((sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) ^ 2 *
            (4 * sol.nsfSourceConst μ κ * sol.maxDensity) +
          (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
            sol.vxSupRemainder μ κ B + sol.vxSupRemainder μ κ B ^ 2) +
          (2 * (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy) *
            sol.vxSupRemainder μ κ B + sol.vxSupRemainder μ κ B ^ 2) *
            (4 * sol.nsfSourceConst μ κ * sol.maxDensity)) by linarith) hc₁.le
    let R_tail : ℝ :=
      (sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
        sol.vxSupRemainder μ κ B) * (2 * sol.maxDensity) +
      (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * B) *
        (1 + sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
          sol.vxSupRemainder μ κ B)
    have htot := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hsum1 hsum2) hsum3) (le_refl (B * R_tail))) hc₂.le
    exact htot.trans_eq (by dsimp only [R_tail]; ring)
  dsimp only [nsfMasterRemainder, nsfMasterRemainderFactor]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) hmin.le

/-- Uniform energy ceiling $B_{\mathcal{E}}(\mu, \kappa) :=
2\,C_{\mathrm{master}}(\mu, \kappa)\,(\mathcal{E}_0 + \mathcal{E}_0^3) \ge \mathcal{E}_0$,
independent of $M$ and $t$ and homogeneous at $\mathcal{E}_0 = 0$. -/
@[expose] def nsfEnergyBound (μ κ : ℝ) : ℝ :=
  let E₀ := sol.nsfInitialEnergy
  2 * sol.nsfMasterBaseCoeff μ κ * (E₀ + E₀ ^ 3)

theorem nsfEnergyBound_def (μ κ : ℝ) :
    sol.nsfEnergyBound μ κ =
      2 * sol.nsfMasterBaseCoeff μ κ * (sol.nsfInitialEnergy + sol.nsfInitialEnergy ^ 3) :=
  rfl

theorem two_le_nsfMasterBaseCoeff (hμ : 0 < μ) (hκ : 0 < κ) :
    2 ≤ sol.nsfMasterBaseCoeff μ κ := by
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hCvx := sol.vxSupCoeff_pos hμ
  have hA₀ := sol.accelExpBase_pos μ κ
  have hC28 := sol.thetatCubicBaseCoeff_pos hμ hκ
  have hmin_pos : 0 < min 1 (sol.nsfDecayRate μ κ) := lt_min zero_lt_one hc₁
  have hmin_le : min 1 (sol.nsfDecayRate μ κ) ≤ 1 := min_le_left _ _
  rw [nsfMasterBaseCoeff, le_div_iff₀ hmin_pos]
  have hpos : 0 ≤ sol.accelExpBase μ κ +
      sol.nsfSourceConst μ κ * sol.vxSupCoeff μ * sol.accelExpBase μ κ /
        sol.nsfDecayRate μ κ + sol.thetatCubicBaseCoeff μ κ := by positivity
  nlinarith

theorem nsfInitialEnergy_le_nsfEnergyBound (hμ : 0 < μ) (hκ : 0 < κ) :
    sol.nsfInitialEnergy ≤ sol.nsfEnergyBound μ κ := by
  rw [nsfEnergyBound_def]
  have hCm := sol.two_le_nsfMasterBaseCoeff hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  nlinarith [pow_nonneg hE₀ 3]

theorem nsfInitialEnergy_lt_nsfEnergyBound_of_pos (hμ : 0 < μ) (hκ : 0 < κ)
    (hE₀_pos : 0 < sol.nsfInitialEnergy) :
    sol.nsfInitialEnergy < sol.nsfEnergyBound μ κ := by
  rw [nsfEnergyBound_def]
  have hCm := sol.two_le_nsfMasterBaseCoeff hμ hκ
  nlinarith [pow_pos hE₀_pos 3]

theorem nsfEnergyBound_nonneg (hμ : 0 < μ) (hκ : 0 < κ) :
    0 ≤ sol.nsfEnergyBound μ κ :=
  sol.nsfInitialEnergy_nonneg.trans (sol.nsfInitialEnergy_le_nsfEnergyBound hμ hκ)

/-- When $\mathcal{E}_0 = 0$, basic energy conservation forces $v \equiv 0$ and $\Theta \equiv 0$,
hence $\mathcal{E}(t) = 0$ for all $t \ge 0$. -/
theorem nsfTotalEnergy_eq_zero_of_initial_zero (hκ : 0 < κ)
    (hE₀ : sol.nsfInitialEnergy = 0) {t : ℝ} (ht : 0 ≤ t) :
    sol.nsfTotalEnergy μ κ t = 0 := by
  have hk0 : sol.initialKineticEnergy = 0 := by
    have := sol.initialKineticEnergy_nonneg; have := sol.initialAccelEnergy_nonneg
    have := sol.initialThermalSqEnergy_nonneg; have := sol.initialTempDerivEnergy_nonneg
    linarith [sol.nsfInitialEnergy_def]
  have hth20 : sol.initialThermalSqEnergy = 0 := by
    have := sol.initialKineticEnergy_nonneg; have := sol.initialAccelEnergy_nonneg
    have := sol.initialThermalSqEnergy_nonneg; have := sol.initialTempDerivEnergy_nonneg
    linarith [sol.nsfInitialEnergy_def]
  have hv0_z : ∀ x ∈ Set.Icc (-1 : ℝ) 1, v₀ x = 0 :=
    fun _ hx ↦ eq_zero_on_Icc_of_integral_mul_sq_eq_zero sol.ρ₀_cont
      (fun _ hy ↦ sol.ρ₀_pos hy) sol.v₀_cont hk0 hx
  have hΘ0_z : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Θ₀ x = 0 :=
    fun _ hx ↦ eq_zero_on_Icc_of_integral_mul_sq_eq_zero sol.ρ₀_cont
      (fun _ hy ↦ sol.ρ₀_pos hy) sol.Θ₀_cont hth20 hx
  have hbasic0 : sol.basicInitialEnergy = 0 := by
    have hΘ1 : sol.initialThermalEnergy = 0 := by
      change ∫ x in (-1 : ℝ)..1, ρ₀ x * Θ₀ x = 0
      have hcongr : ∫ x in (-1 : ℝ)..1, ρ₀ x * Θ₀ x = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr; intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only; rw [hΘ0_z x hx, mul_zero]
      rw [hcongr]; simp
    change (1 / 2) * sol.initialKineticEnergy + sol.initialThermalEnergy = 0
    rw [hk0, hΘ1]; ring
  have hv_z : ∀ s ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.v x s = 0 := by
    intro s hs
    have hb := sol.basic_energy_le_initial hκ hs
    rw [hbasic0] at hb
    have hΘ_int_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sol.Θ_nonneg hx hs)
    have hv_int_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    exact fun _ hx ↦ eq_zero_on_Icc_of_integral_mul_sq_eq_zero sol.ρ₀_cont
      (fun _ hy ↦ sol.ρ₀_pos hy) (sliceCl sol.v_cont hs) (by linarith) hx
  have hΘ_z : ∀ s ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.Θ x s = 0 := by
    intro s hs x hx
    have hb := sol.basic_energy_le_initial hκ hs
    rw [hbasic0] at hb
    have hΘ_int_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.Θ y s :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ₀_pos hy).le (sol.Θ_nonneg hy hs)
    have hv_int_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.v y s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ₀_pos hy).le (sq_nonneg _)
    have hsq_eq : ∫ y in (-1 : ℝ)..1, ρ₀ y * Real.sqrt (sol.Θ y s) ^ 2 = 0 := by
      have hc : ∫ y in (-1 : ℝ)..1, ρ₀ y * Real.sqrt (sol.Θ y s) ^ 2 =
          ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.Θ y s := by
        apply intervalIntegral.integral_congr; intro y hy
        rw [Set.uIcc_of_le (by norm_num)] at hy; dsimp only
        rw [Real.sq_sqrt (sol.Θ_nonneg hy hs)]
      linarith
    have hsqrt_z := eq_zero_on_Icc_of_integral_mul_sq_eq_zero
      (g := fun y ↦ Real.sqrt (sol.Θ y s)) sol.ρ₀_cont
      (fun _ hy ↦ sol.ρ₀_pos hy) (Real.continuous_sqrt.comp_continuousOn (sliceCl sol.Θ_cont hs))
      hsq_eq hx
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hsqrt_z
    simpa only [Real.sq_sqrt (sol.Θ_nonneg hx hs), zero_pow (by norm_num : 2 ≠ 0)] using hsq
  have hderiv_x_z : ∀ {f : ℝ → ℝ} {f' : ℝ → ℝ},
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, f y = 0) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' y) y) →
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, f' y = 0 := by
    intro f f' hf0 hfd y hy
    have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (f' y) (Set.Icc (-1) 1) y :=
      (hfd y hy).hasDerivWithinAt.congr (fun z hz ↦ (hf0 z hz).symm) (hf0 y hy).symm
    have hdz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Icc (-1) 1) y :=
      hasDerivWithinAt_const y _ 0
    have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) y hy
    exact (hd0.derivWithin hu).symm.trans (hdz.derivWithin hu)
  have hderiv_t_z : ∀ {g : ℝ → ℝ} {g' : ℝ → ℝ},
      (∀ r ∈ Set.Ici (0 : ℝ), g r = 0) →
      (∀ r ≥ 0, HasDerivWithinAt g (g' r) (Set.Ici 0) r) →
      ∀ r ≥ 0, g' r = 0 := by
    intro g g' hg0 hgd r hr
    have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (g' r) (Set.Ici 0) r :=
      (hgd r hr).congr (fun τ hτ ↦ (hg0 τ hτ).symm) (hg0 r hr).symm
    have hdz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Ici 0) r :=
      hasDerivWithinAt_const r _ 0
    have hu := uniqueDiffOn_Ici 0 r hr
    exact (hd0.derivWithin hu).symm.trans (hdz.derivWithin hu)
  have hvx_z : ∀ s ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.vx x s = 0 :=
    fun s hs ↦ hderiv_x_z (hv_z s hs) (fun x hx ↦ sol.hasDerivAt_v_x hs hx)
  have hvt_z : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ s ≥ 0, sol.vt x s = 0 :=
    fun x hx ↦ hderiv_t_z (fun s hs ↦ hv_z s hs x hx) (fun s hs ↦ sol.hasDerivWithinAt_v_t hx hs)
  have hvxt_z : ∀ s ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.vxt x s = 0 :=
    fun s hs ↦ hderiv_x_z (fun x hx ↦ hvt_z x hx s hs) (fun x hx ↦ sol.hasDerivAt_vt_x hs hx)
  have hΘx_z : ∀ s ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.Θx x s = 0 :=
    fun s hs ↦ hderiv_x_z (hΘ_z s hs) (fun x hx ↦ sol.hasDerivAt_Θ_x hs hx)
  have hΘt_z : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ s ≥ 0, sol.Θt x s = 0 :=
    fun x hx ↦ hderiv_t_z (fun s hs ↦ hΘ_z s hs x hx) (fun s hs ↦ sol.hasDerivWithinAt_Θ_t hx hs)
  have hΘxt_z : ∀ s ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.Θxt x s = 0 :=
    fun s hs ↦ hderiv_x_z (fun x hx ↦ hΘt_z x hx s hs) (fun x hx ↦ sol.hasDerivAt_Θt_x hs hx)
  have hint_z : ∀ {h : ℝ → ℝ}, (∀ x ∈ Set.Icc (-1 : ℝ) 1, h x = 0) →
      ∫ x in (-1 : ℝ)..1, h x = 0 := by
    intro h hh
    have hc : ∫ x in (-1 : ℝ)..1, h x = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx; exact hh x hx
    rw [hc]; simp
  rw [nsfTotalEnergy_def]; dsimp only []
  rw [hint_z (fun x hx ↦ by rw [hv_z t ht x hx]; ring),
    hint_z (fun x hx ↦ by rw [hvt_z x hx t ht]; ring),
    hint_z (fun x hx ↦ by rw [hΘ_z t ht x hx]; ring),
    hint_z (fun x hx ↦ by rw [hΘt_z x hx t ht]; ring)]
  have hs1 : ∫ s in (0 : ℝ)..t, Real.exp (sol.nsfDecayRate μ κ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) = 0 := by
    have hc : (∫ s in (0 : ℝ)..t, Real.exp (sol.nsfDecayRate μ κ * s) *
        ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2)) =
        ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; intro s hs
      rw [Set.uIcc_of_le ht] at hs; dsimp only
      rw [hint_z (fun x hx ↦ by rw [hvx_z s hs.1 x hx]; ring),
        hint_z (fun x hx ↦ by rw [hvxt_z s hs.1 x hx]; ring)]; ring
    rw [hc]; simp
  have hs2 : ∫ s in (0 : ℝ)..t, Real.exp (sol.nsfDecayRate μ κ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2) = 0 := by
    have hc : (∫ s in (0 : ℝ)..t, Real.exp (sol.nsfDecayRate μ κ * s) *
        ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)) =
        ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; intro s hs
      rw [Set.uIcc_of_le ht] at hs; dsimp only
      rw [hint_z (fun x hx ↦ by rw [hΘx_z s hs.1 x hx]; ring),
        hint_z (fun x hx ↦ by rw [hΘxt_z s hs.1 x hx]; ring)]; ring
    rw [hc]; simp
  rw [hs1, hs2]; ring

/-- **Uniform energy closure on $[0, T]$**: under `AprioriTempBound T`,
zero initial momentum, $M \ge 1$, and
$4\,Q_{\mathrm{fac}}(\mu, \kappa, B_{\mathcal{E}}) \le M^4$,
every $t \in [0, T]$ satisfies $\mathcal{E}(t) \le B_{\mathcal{E}}(\mu, \kappa)$ (with strict
inequality whenever $\mathcal{E}_0 > 0$). -/
theorem nsf_energy_closed_on_interval (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hM_rem : 4 * sol.nsfMasterRemainderFactor μ κ (sol.nsfEnergyBound μ κ) ≤ M ^ 4)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    sol.nsfTotalEnergy μ κ t ≤ sol.nsfEnergyBound μ κ := by
  rcases eq_or_lt_of_le sol.nsfInitialEnergy_nonneg with hE₀_eq | hE₀_pos
  · rw [sol.nsfTotalEnergy_eq_zero_of_initial_zero hκ hE₀_eq.symm ht.1]
    exact sol.nsfEnergyBound_nonneg hμ hκ
  · let B := sol.nsfEnergyBound μ κ
    have hE₀_lt_B := sol.nsfInitialEnergy_lt_nsfEnergyBound_of_pos hμ hκ hE₀_pos
    have hB_pos : 0 < B := hE₀_pos.trans hE₀_lt_B
    have hM_pos : 0 < M := by linarith
    have hM4_pos : 0 < M ^ 4 := by positivity
    let Φ : ℝ → ℝ := fun s ↦ sol.nsfTotalEnergy μ κ (min s T)
    have hΦ_cont : ContinuousOn Φ (Set.Ici 0) :=
      (sol.nsfTotalEnergy_continuousOn μ κ).comp
        (continuous_id.min continuous_const).continuousOn
        (fun _ hs ↦ le_min hs (ht.1.trans ht.2))
    have hΦ0 : Φ 0 < B := by
      dsimp only [Φ]
      rw [min_eq_left (ht.1.trans ht.2), sol.nsfTotalEnergy_zero]
      exact hE₀_lt_B
    have hstep : ∀ s ≥ 0, Φ s ≤ B → Φ s < B := by
      intro s hs hΦ_le
      let s' := min s T
      have hs'_mem : s' ∈ Set.Icc (0 : ℝ) T := ⟨le_min hs (ht.1.trans ht.2), min_le_right _ _⟩
      have hE_nn : 0 ≤ sol.nsfTotalEnergy μ κ s' := sol.nsfTotalEnergy_nonneg μ κ hs'_mem.1
      have hmaster := sol.nsf_master_energy_ineq hμ hκ hM hmom hap hs'_mem
      have hQ_mono := sol.nsfMasterRemainder_mono hμ hκ hE_nn hΦ_le
      have hQ_fac := sol.nsfMasterRemainder_le_mul_factor hμ hκ
        (sol.nsfInitialEnergy_le_nsfEnergyBound hμ hκ)
      have hrem_le : (1 / M ^ 4) *
          sol.nsfMasterRemainder μ κ (sol.nsfTotalEnergy μ κ s') ≤ (1 / 4) * B := by
        have h1 : (1 / M ^ 4) * sol.nsfMasterRemainder μ κ (sol.nsfTotalEnergy μ κ s') ≤
            (1 / M ^ 4) * (B * sol.nsfMasterRemainderFactor μ κ B) :=
          mul_le_mul_of_nonneg_left (hQ_mono.trans hQ_fac) (by positivity)
        have h2 : (1 / M ^ 4) * sol.nsfMasterRemainderFactor μ κ B ≤ 1 / 4 := by
          rw [one_div_mul_eq_div, div_le_iff₀ hM4_pos]; linarith
        have h3 : (1 / M ^ 4) * (B * sol.nsfMasterRemainderFactor μ κ B) ≤ (1 / 4) * B := by
          have hm := mul_le_mul_of_nonneg_right h2 hB_pos.le
          linarith [show (1 / M ^ 4) * (B * sol.nsfMasterRemainderFactor μ κ B) =
            ((1 / M ^ 4) * sol.nsfMasterRemainderFactor μ κ B) * B by ring]
        exact h1.trans h3
      have hbase_eq : sol.nsfMasterBaseCoeff μ κ *
          (sol.nsfInitialEnergy + sol.nsfInitialEnergy ^ 3) = (1 / 2) * B := by
        dsimp only [B, nsfEnergyBound]; ring
      dsimp only [Φ]
      linarith
    have hlt := bootstrap_lt_of_continuousOn hΦ_cont hΦ0 hstep ht.1
    dsimp only [Φ] at hlt
    rw [min_eq_left ht.2] at hlt
    exact hlt.le

/-- **Global continuity bootstrap closing `\eqref{asmp:aprior}` and `\eqref{nsf:030}` on
$[0, \infty)$ (`\label{nsf:030}`–`\label{nsf:032}`)**: for any $M \ge 1$ satisfying
$$4\,Q_{\mathrm{fac}}(\mu, \kappa, B_{\mathcal{E}}) \le M^4 \qquad\text{and}\qquad
\frac{4\,\rho_{\max}\sqrt{2\,(G_0 + (\mathfrak{c}_1 + 1)\,B_{\mathcal{E}})}}{\mu\,\mathfrak{c}_1}
\le M^2,$$
both `sol.AprioriTempBound T` (for all $T \ge 0$) and
$\mathcal{E}(t) \le B_{\mathcal{E}}(\mu, \kappa)$ (for all $t \ge 0$) hold unconditionally. -/
theorem nsf_global_apriori_and_energy (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hM_rem : 4 * sol.nsfMasterRemainderFactor μ κ (sol.nsfEnergyBound μ κ) ≤ M ^ 4)
    (hM_ap : 4 * sol.maxDensity *
      Real.sqrt (2 * (sol.initialTempGradEnergy +
        (sol.nsfDecayRate μ κ + 1) * sol.nsfEnergyBound μ κ)) /
      (μ * sol.nsfDecayRate μ κ) ≤ M ^ 2)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0) :
    (∀ {T : ℝ}, 0 ≤ T → sol.AprioriTempBound T) ∧
    (∀ {t : ℝ}, 0 ≤ t → sol.nsfTotalEnergy μ κ t ≤ sol.nsfEnergyBound μ κ) := by
  let c₁ := sol.nsfDecayRate μ κ
  let B := sol.nsfEnergyBound μ κ
  let G₀ := sol.initialTempGradEnergy
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hB_nn := sol.nsfEnergyBound_nonneg hμ hκ
  have hG₀ := sol.initialTempGradEnergy_nonneg
  have hρ := sol.maxDensity_pos
  have hM_pos : 0 < M := by linarith
  have hΘx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_cl (g := fun x s ↦ sol.Θx x s ^ 2) (sol.Θx_cont.pow 2)
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hΘx2_cont)
  have hg_nn : ∀ s ≥ 0, 0 ≤ g s := fun _ _ ↦ Real.sqrt_nonneg _
  let Ψ : ℝ → ℝ := fun t ↦ (sol.maxDensity / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t, g s
  have hΨ_cont : ContinuousOn Ψ (Set.Ici 0) := by
    refine continuousOn_const.mul fun t ht ↦ ?_
    have hint0 : IntervalIntegrable g volume 0 t := intIccCl ht (hg_cont.mono fun _ h ↦ h.1)
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hmeas : StronglyMeasurableAtFilter g (𝓝[>] 0) volume :=
        ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
          (hg_cont.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
            measurableSet_Ioo⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint0 hmeas
        ((hg_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self)).continuousWithinAt
    · have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
        (hg_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos
      exact (intervalIntegral.integral_hasDerivAt_right hint0 hmeas
        (hg_cont.continuousAt (Ici_mem_nhds ht_pos))).continuousAt.continuousWithinAt
  have hΨ0 : Ψ 0 < 1 := by simp [Ψ]
  have hρΘ_le_g : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {s : ℝ}, 0 ≤ s →
      ρ₀ x * sol.Θ x s ≤ sol.maxDensity * g s := by
    intro x hx s hs
    have hsup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
      (fun y hy ↦ sol.hasDerivAt_Θ_x hs hy) (sliceCl sol.Θx_cont hs)
      (sol.Θ_bc_left hs) hx
    have hΘ_le : sol.Θ x s ≤ g s := by
      have h1 : sol.Θ x s ^ 2 ≤ g s ^ 2 := by
        dsimp only [g]
        rw [Real.sq_sqrt (mul_nonneg (by norm_num)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))]
        exact hsup
      nlinarith [sol.Θ_nonneg hx hs, hg_nn s hs]
    exact mul_le_mul (sol.le_maxDensity hx) hΘ_le (sol.Θ_nonneg hx hs) hρ.le
  have hint_le_Ψ : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
      (1 / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s ≤ Ψ t := by
    intro x hx t ht
    have hΘ_slice : ContinuousOn (fun s ↦ ρ₀ x * sol.Θ x s) (Set.Icc 0 t) :=
      continuousOn_const.mul (sol.Θ_cont.comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hx, hs.1⟩)
    have hmono := intervalIntegral.integral_mono_on ht
      (intIccCl ht hΘ_slice)
      (intIccCl ht ((continuousOn_const.mul hg_cont).mono fun _ h ↦ h.1))
      (fun s hs ↦ hρΘ_le_g hx hs.1)
    dsimp only [Pi.mul_apply] at hmono
    have hrhs : (∫ u in (0 : ℝ)..t, sol.maxDensity * g u) =
        sol.maxDensity * ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.integral_const_mul sol.maxDensity g
    rw [hrhs] at hmono
    have hm := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / (μ * M ^ 2))
    dsimp only [Ψ]
    linarith [show (1 / (μ * M ^ 2)) * (sol.maxDensity * ∫ s in (0 : ℝ)..t, g s) =
      (sol.maxDensity / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t, g s by ring]
  have hΨ_mono : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → Ψ t₁ ≤ Ψ t₂ := by
    intro t₁ t₂ ht₁ ht₁₂
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intIccCl ht₁ (hg_cont.mono fun _ h ↦ h.1))
      (intIccCl ht₁₂ (hg_cont.mono fun _ h ↦ ht₁.trans h.1))
    have hrem : 0 ≤ ∫ s in t₁..t₂, g s :=
      intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦ hg_nn s (ht₁.trans hs.1)
    dsimp only [Ψ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hstep : ∀ T ≥ 0, Ψ T ≤ 1 → Ψ T < 1 := by
    intro T hT hΨ_le
    have hap : sol.AprioriTempBound T := fun x hx t ht ↦
      (hint_le_Ψ hx ht.1).trans ((hΨ_mono ht.1 ht.2).trans hΨ_le)
    let K_grad := Real.sqrt (2 * (G₀ + (c₁ + 1) * B))
    have hK_nn : 0 ≤ K_grad := Real.sqrt_nonneg _
    have hg_exp : ∀ s ∈ Set.Icc (0 : ℝ) T, g s ≤ K_grad * Real.exp (-(c₁ / 2) * s) := by
      intro s hs
      have hE_lt := sol.nsf_energy_closed_on_interval hμ hκ hM hM_rem hmom hap hs
      have hΘx_bd := sol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ hs.1 le_rfl
      have hΘx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have hexp_pos := Real.exp_pos (c₁ * s)
      have h2_le : 2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 ≤
          (K_grad * Real.exp (-(c₁ / 2) * s)) ^ 2 := by
        have hK_sq : K_grad ^ 2 = 2 * (G₀ + (c₁ + 1) * B) :=
          Real.sq_sqrt (by positivity)
        have hexp_sq : Real.exp (-(c₁ / 2) * s) ^ 2 * Real.exp (c₁ * s) = 1 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          ring_nf
          exact Real.exp_zero
        have hbd1 : Real.exp (c₁ * s) * (2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) ≤ K_grad ^ 2 := by
          dsimp only [G₀, B, c₁] at hΘx_bd hE_lt hK_sq ⊢
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hbd1 (sq_nonneg (Real.exp (-(c₁ / 2) * s)))
        have hlhs : Real.exp (-(c₁ / 2) * s) ^ 2 *
            (Real.exp (c₁ * s) * (2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) =
            2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 := by
          calc
            Real.exp (-(c₁ / 2) * s) ^ 2 *
                (Real.exp (c₁ * s) * (2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) =
                (Real.exp (-(c₁ / 2) * s) ^ 2 * Real.exp (c₁ * s)) *
                  (2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) := by ring
            _ = 2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 := by rw [hexp_sq, one_mul]
        linarith [show Real.exp (-(c₁ / 2) * s) ^ 2 * K_grad ^ 2 =
          (K_grad * Real.exp (-(c₁ / 2) * s)) ^ 2 by ring]
      have hgsq : g s ^ 2 = 2 * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 := Real.sq_sqrt (by positivity)
      have hK_pos : 0 ≤ K_grad * Real.exp (-(c₁ / 2) * s) :=
        mul_nonneg hK_nn (Real.exp_pos _).le
      nlinarith [hg_nn s hs.1, hK_pos]
    have hint_exp : ∫ s in (0 : ℝ)..T, Real.exp (-(c₁ / 2) * s) ≤ 2 / c₁ := by
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(c₁ / 2) * s)) (Set.Icc 0 T) :=
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id (s := Set.Ici (0 : ℝ))))).mono fun _ h ↦ h.1
      have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun r : ℝ ↦ -(2 / c₁) * Real.exp (-(c₁ / 2) * r))
            (Real.exp (-(c₁ / 2) * s)) s := by
        intro s _
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c₁ / 2) * r))
            (-(c₁ / 2) * Real.exp (-(c₁ / 2) * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(c₁ / 2))).exp
        convert hexp.const_mul (-(2 / c₁)) using 1
        have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (intIccCl hT hexp_cont)]
      simp only [mul_zero, Real.exp_zero]
      have hpos : 0 ≤ (2 / c₁) * Real.exp (-(c₁ / 2) * T) := by positivity
      linarith
    have hint_g : ∫ s in (0 : ℝ)..T, g s ≤ K_grad * (2 / c₁) := by
      have hmono := intervalIntegral.integral_mono_on hT
        (intIccCl hT (hg_cont.mono fun _ h ↦ h.1))
        (intIccCl hT (((continuousOn_const (c := K_grad)).mul
          (Real.continuous_exp.comp_continuousOn
            ((continuousOn_const (c := -(c₁ / 2))).mul
              (continuousOn_id (s := Set.Ici (0 : ℝ)))))).mono fun _ h ↦ h.1))
        hg_exp
      dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] at hmono
      have hrhs : (∫ u in (0 : ℝ)..T, K_grad * Real.exp (-(c₁ / 2) * u)) =
          K_grad * ∫ s in (0 : ℝ)..T, Real.exp (-(c₁ / 2) * s) :=
        intervalIntegral.integral_const_mul K_grad _
      rw [hrhs] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hint_exp hK_nn)
    have hΨ_half : Ψ T ≤ 1 / 2 := by
      dsimp only [Ψ]
      have h1 : (sol.maxDensity / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..T, g s ≤
          (sol.maxDensity / (μ * M ^ 2)) * (K_grad * (2 / c₁)) :=
        mul_le_mul_of_nonneg_left hint_g (by positivity)
      have h2 : (sol.maxDensity / (μ * M ^ 2)) * (K_grad * (2 / c₁)) ≤ 1 / 2 := by
        have hrew : (sol.maxDensity / (μ * M ^ 2)) * (K_grad * (2 / c₁)) =
            (4 * sol.maxDensity * K_grad / (μ * c₁)) / (2 * M ^ 2) := by
          have := hμ.ne'; have := hc₁.ne'; have := hM_pos.ne'
          field_simp
          ring
        rw [hrew, div_le_iff₀ (by positivity)]
        dsimp only [K_grad, G₀, B, c₁] at hM_ap ⊢
        linarith
      linarith
    linarith
  have hΨ_all : ∀ {t : ℝ}, 0 ≤ t → Ψ t < 1 :=
    fun {t} ht ↦ bootstrap_lt_of_continuousOn hΨ_cont hΨ0 hstep ht
  refine ⟨fun {T} hT x hx t ht ↦ ?_, fun {t} ht ↦ ?_⟩
  · exact (hint_le_Ψ hx ht.1).trans ((hΨ_mono ht.1 ht.2).trans (hΨ_all hT).le)
  · exact sol.nsf_energy_closed_on_interval hμ hκ hM hM_rem hmom
      (fun x hx s hs ↦ (hint_le_Ψ hx hs.1).trans ((hΨ_mono hs.1 hs.2).trans (hΨ_all ht).le))
      ⟨ht, le_rfl⟩

end LagrangianNSFSol

end
end

end Papers.arxiv_2504_05130
