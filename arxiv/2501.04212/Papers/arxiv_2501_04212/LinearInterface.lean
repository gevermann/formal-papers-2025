module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.LinearCore

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Linear Hyperbolic Interface Relation `(4.25)`/`(4.30)` and `(dandiao)` (Remark 4.4)

Formalizes the implicit core-radius equation `L(ρ, R, λ) = 0` for the linear model `(fhg)`,
exact sign bounds on `∂_ρ L` and `∂_λ L`, uniqueness & joint continuity of `ρ(R, λ)` on
`(R_c, +∞) × [0, 1]`, and the implicit differentiation result `∂_λ ρ = -∂_λ L / ∂_ρ L > 0`
(`(dandiao)`, `main.tex` L1950–1968).

## Source correspondence

- `main.tex`, Section 4 (`\begin{rem}`, lines 1950–1968 and
  1996–1999; equation `\label{dandiao}`).
-/

public section

open Filter Function Metric Real Set Topology

namespace Papers.arxiv_2501_04212

/-! ### 1. Implicit Interface Function `L(ρ, R, λ)` and Core Radius `ρ(R, λ)` -/

/-- Implicit interface function `(4.25)` (`0 < λ ≤ 1`) and `(4.30)` (`λ = 0`):
`L(ρ, R, λ) = cothMul(√λ ρ) sinh(R - ρ) + ρ cosh(R - ρ) - (σ̄ / σ̂) R`. -/
noncomputable def linearInterfaceL (σHat σBar ρ R lam : ℝ) : ℝ :=
  cothMul (Real.sqrt lam * ρ) * Real.sinh (R - ρ) + ρ * Real.cosh (R - ρ) - (σBar / σHat) * R

theorem linearInterfaceL_def (σHat σBar ρ R lam : ℝ) :
    linearInterfaceL σHat σBar ρ R lam =
      cothMul (Real.sqrt lam * ρ) * Real.sinh (R - ρ) +
        ρ * Real.cosh (R - ρ) - (σBar / σHat) * R := by rfl

/-- Explicit core radius `ρ(R, λ)` in the linear model: `twoLayerCoreRadius` for `0 < λ` and
`auxCoreRadius ... 0` for `λ ≤ 0`. -/
noncomputable def linearCoreRadius (σHat σBar R lam : ℝ) : ℝ :=
  if lam ≤ 0 then auxCoreRadius (linearConsumption 1 0) 0 σHat σBar R 0
  else twoLayerCoreRadius (linearConsumption 1 0) (linearConsumption lam 0) 0 σHat σBar R

theorem linearCoreRadius_def (σHat σBar R lam : ℝ) :
    linearCoreRadius σHat σBar R lam =
      if lam ≤ 0 then auxCoreRadius (linearConsumption 1 0) 0 σHat σBar R 0
      else twoLayerCoreRadius (linearConsumption 1 0) (linearConsumption lam 0) 0 σHat σBar R := by
  rfl

theorem linearCoreRadius_zero (σHat σBar R : ℝ) :
    linearCoreRadius σHat σBar R 0 = auxCoreRadius (linearConsumption 1 0) 0 σHat σBar R 0 := by
  rw [linearCoreRadius_def, ite_eq_left le_rfl]

theorem linearCoreRadius_of_pos {σHat σBar R lam : ℝ} (hlam : 0 < lam) :
    linearCoreRadius σHat σBar R lam =
      twoLayerCoreRadius (linearConsumption 1 0) (linearConsumption lam 0) 0 σHat σBar R := by
  rw [linearCoreRadius_def, ite_eq_right hlam.not_ge]

/-- Explicit `ρ`-partial derivative formula `∂_ρ L(ρ, R, λ)` on `λ > 0` (`λ = 0` gives
`-ρ sinh(R - ρ)`). -/
noncomputable def linearInterfaceL_dRho (ρ R lam : ℝ) : ℝ :=
  if lam ≤ 0 then -ρ * Real.sinh (R - ρ)
  else (Real.sqrt lam * cothMulDeriv (Real.sqrt lam * ρ) - ρ) * Real.sinh (R - ρ) +
    (1 - cothMul (Real.sqrt lam * ρ)) * Real.cosh (R - ρ)

theorem linearInterfaceL_dRho_def (ρ R lam : ℝ) :
    linearInterfaceL_dRho ρ R lam =
      if lam ≤ 0 then -ρ * Real.sinh (R - ρ)
      else (Real.sqrt lam * cothMulDeriv (Real.sqrt lam * ρ) - ρ) * Real.sinh (R - ρ) +
        (1 - cothMul (Real.sqrt lam * ρ)) * Real.cosh (R - ρ) := by rfl

/-- Explicit `λ`-partial derivative formula `∂_λ L(ρ, R, λ)` for `λ > 0`. -/
noncomputable def linearInterfaceL_dLam (ρ R lam : ℝ) : ℝ :=
  cothMulDeriv (Real.sqrt lam * ρ) * (ρ / (2 * Real.sqrt lam)) * Real.sinh (R - ρ)

theorem linearInterfaceL_dLam_def (ρ R lam : ℝ) :
    linearInterfaceL_dLam ρ R lam =
      cothMulDeriv (Real.sqrt lam * ρ) * (ρ / (2 * Real.sqrt lam)) * Real.sinh (R - ρ) := by rfl

/-- Explicit `R`-partial derivative formula `∂_R L(ρ, R, λ)`. -/
noncomputable def linearInterfaceL_dR (σHat σBar ρ R lam : ℝ) : ℝ :=
  cothMul (Real.sqrt lam * ρ) * Real.cosh (R - ρ) + ρ * Real.sinh (R - ρ) - σBar / σHat

theorem linearInterfaceL_dR_def (σHat σBar ρ R lam : ℝ) :
    linearInterfaceL_dR σHat σBar ρ R lam =
      cothMul (Real.sqrt lam * ρ) * Real.cosh (R - ρ) + ρ * Real.sinh (R - ρ) - σBar / σHat := by
  rfl

/-! ### 2. Partial Derivative Signs, Strict Monotonicity, and Implicit Regularity -/

/-- Sign of the partial derivatives `(dandiao)_1`, `(dandiao)_2` of `L`:
- `∂_ρ L < 0` for all `0 < ρ < R` and `0 ≤ λ ≤ 1`;
- `∂_λ L > 0` for all `0 < ρ < R` and `0 < λ`. -/
theorem linearInterfaceL_partials_sign {ρ R lam : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    (0 ≤ lam → lam ≤ 1 → linearInterfaceL_dRho ρ R lam < 0) ∧
    (0 < lam → 0 < linearInterfaceL_dLam ρ R lam) := by
  have hs_pos : 0 < Real.sinh (R - ρ) := Real.sinh_pos_iff.mpr (sub_pos.mpr hρR)
  have hc_pos : 0 < Real.cosh (R - ρ) := Real.cosh_pos _
  refine ⟨fun hlam0 hlam1 ↦ ?_, fun hlam0 ↦ ?_⟩
  · rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · rw [linearInterfaceL_dRho_def, ite_eq_left le_rfl]
      nlinarith
    · rw [linearInterfaceL_dRho_def, ite_eq_right hlam_pos.not_ge]
      have ha : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
      have hx : 0 < Real.sqrt lam * ρ := mul_pos ha hρ
      have hcoth := cothMul_gt_one hx
      have hcd := (cothMulDeriv_pos_and_lt hx).2
      have hterm1 : Real.sqrt lam * cothMulDeriv (Real.sqrt lam * ρ) - ρ < 0 := by
        have h1 : Real.sqrt lam * cothMulDeriv (Real.sqrt lam * ρ) <
            Real.sqrt lam * (Real.sqrt lam * ρ) := mul_lt_mul_of_pos_left hcd ha
        have h2 : Real.sqrt lam * (Real.sqrt lam * ρ) = lam * ρ := by
          calc Real.sqrt lam * (Real.sqrt lam * ρ)
              = (Real.sqrt lam) ^ 2 * ρ := by ring
            _ = lam * ρ := by rw [Real.sq_sqrt hlam0]
        have h3 : lam * ρ ≤ ρ := by nlinarith
        linarith
      nlinarith
  · rw [linearInterfaceL_dLam_def]
    have ha : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
    have hcd := (cothMulDeriv_pos_and_lt (mul_pos ha hρ)).1
    exact mul_pos (mul_pos hcd (div_pos hρ (mul_pos two_pos ha))) hs_pos

/-- Joint `HasFDerivAt` of `L` in `(ρ, (R, λ))` at any `ρ > 0`, `λ > 0`. -/
private lemma linearInterfaceL_hasFDerivAt {σHat σBar ρ₀ R₀ lam₀ : ℝ}
    (hρ : 0 < ρ₀) (hlam : 0 < lam₀) :
    HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ linearInterfaceL σHat σBar q.1 q.2.1 q.2.2)
      ((linearInterfaceL_dRho ρ₀ R₀ lam₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
       ((linearInterfaceL_dR σHat σBar ρ₀ R₀ lam₀) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (linearInterfaceL_dLam ρ₀ R₀ lam₀) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (ρ₀, (R₀, lam₀)) := by
  have ha : 0 < Real.sqrt lam₀ := Real.sqrt_pos.mpr hlam
  have hx_ne : Real.sqrt lam₀ * ρ₀ ≠ 0 := (mul_pos ha hρ).ne'
  set pt : ℝ × (ℝ × ℝ) := (ρ₀, (R₀, lam₀))
  have h1 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ q.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) pt := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) pt :=
    hasFDerivAt_fst.comp pt hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) pt :=
    hasFDerivAt_snd.comp pt hasFDerivAt_snd
  have h_sqrt : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ Real.sqrt q.2.2)
      ((1 / (2 * Real.sqrt lam₀)) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) pt := by
    change HasFDerivAt (Real.sqrt ∘ fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) _ pt
    exact (Real.hasDerivAt_sqrt hlam.ne').comp_hasFDerivAt pt h3
  have h_arg : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ Real.sqrt q.2.2 * q.1)
      (Real.sqrt lam₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (ρ₀ / (2 * Real.sqrt lam₀)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) pt := by
    refine (h_sqrt.fun_mul h1).congr_fderiv (ContinuousLinearMap.ext fun ⟨dρ, dR, dlam⟩ ↦ ?_)
    simp [pt, smul_eq_mul]
    ring
  have h_coth : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ cothMul (Real.sqrt q.2.2 * q.1))
      (cothMulDeriv (Real.sqrt lam₀ * ρ₀) •
        (Real.sqrt lam₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (ρ₀ / (2 * Real.sqrt lam₀)) •
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) pt := by
    change HasFDerivAt (cothMul ∘ fun q : ℝ × (ℝ × ℝ) ↦ Real.sqrt q.2.2 * q.1) _ pt
    exact (hasDerivAt_cothMul hx_ne).comp_hasFDerivAt pt h_arg
  have h_diff : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1 - q.1)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
        ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) pt :=
    h2.fun_sub h1
  have h_sinh : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ Real.sinh (q.2.1 - q.1))
      (Real.cosh (R₀ - ρ₀) •
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) pt :=
    h_diff.sinh
  have h_cosh : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ Real.cosh (q.2.1 - q.1))
      (Real.sinh (R₀ - ρ₀) •
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) pt :=
    h_diff.cosh
  have h_tot := ((h_coth.fun_mul h_sinh).fun_add (h1.fun_mul h_cosh)).fun_sub
    (h2.const_mul (σBar / σHat))
  have h_fn : (fun q : ℝ × (ℝ × ℝ) ↦ cothMul (Real.sqrt q.2.2 * q.1) * Real.sinh (q.2.1 - q.1) +
      q.1 * Real.cosh (q.2.1 - q.1) - (σBar / σHat) * q.2.1) =
      fun q : ℝ × (ℝ × ℝ) ↦ linearInterfaceL σHat σBar q.1 q.2.1 q.2.2 := by
    ext q; rw [linearInterfaceL_def]
  rw [h_fn] at h_tot
  refine h_tot.congr_fderiv (ContinuousLinearMap.ext fun ⟨dρ, dR, dlam⟩ ↦ ?_)
  simp [pt, linearInterfaceL_dRho_def, linearInterfaceL_dR_def, linearInterfaceL_dLam_def,
    hlam.not_ge]
  ring

/-- On `(0, R)` (for `0 ≤ λ ≤ 1`), `ρ ↦ L(ρ, R, λ)` is strictly decreasing. -/
theorem strictAntiOn_linearInterfaceL_rho {σHat σBar R lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) :
    StrictAntiOn (fun ρ ↦ linearInterfaceL σHat σBar ρ R lam) (Ioo 0 R) := by
  have hdiff : ∀ ρ ∈ Ioo 0 R, HasDerivAt (fun ρ' ↦ linearInterfaceL σHat σBar ρ' R lam)
      (linearInterfaceL_dRho ρ R lam) ρ := fun ρ hρ ↦ by
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · have hc : (fun ρ' ↦ linearInterfaceL σHat σBar ρ' R 0) = fun ρ' ↦
          Real.sinh (R - ρ') + ρ' * Real.cosh (R - ρ') - (σBar / σHat) * R := by
        ext ρ'; rw [linearInterfaceL_def, Real.sqrt_zero, zero_mul, cothMul_zero, one_mul]
      rw [hc]
      have hsub : HasDerivAt (fun ρ' : ℝ ↦ R - ρ') (-1) ρ := by
        simpa using (hasDerivAt_const ρ R).fun_sub (hasDerivAt_id' ρ)
      have hd1 : HasDerivAt (fun ρ' : ℝ ↦ Real.sinh (R - ρ')) (-Real.cosh (R - ρ)) ρ :=
        hsub.sinh.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun ρ' : ℝ ↦ Real.cosh (R - ρ')) (-Real.sinh (R - ρ)) ρ :=
        hsub.cosh.congr_deriv (by ring)
      exact ((hd1.fun_add ((hasDerivAt_id' ρ).fun_mul hd2)).sub_const _).congr_deriv (by
        rw [linearInterfaceL_dRho_def, ite_eq_left le_rfl]; ring)
    · have h_line : HasFDerivAt (fun ρ' : ℝ ↦ (ρ', (R, lam)))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)) ρ :=
        (hasFDerivAt_id ρ).prodMk (hasFDerivAt_const (R, lam) ρ)
      have hfd := (linearInterfaceL_hasFDerivAt (σHat := σHat) (σBar := σBar) (R₀ := R)
        hρ.1 hlam_pos).comp ρ h_line
      simpa [Function.comp_def] using hfd.hasDerivAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 R)
    (fun ρ hρ ↦ (hdiff ρ hρ).continuousAt.continuousWithinAt) fun ρ hρ ↦ ?_
  rw [interior_Ioo] at hρ
  rw [(hdiff ρ hρ).deriv]
  exact (linearInterfaceL_partials_sign hρ.1 hρ.2).1 hlam0 hlam1

/-- Uniqueness & exact characterization `(4.25)` and `(4.30)`: for `R > R_c` and `0 ≤ λ ≤ 1`,
`0 < ρ(R, λ) < R`, and for any `ρ ∈ (0, R)`, `L(ρ, R, λ) = 0 ↔ ρ = ρ(R, λ)`. -/
theorem linearInterfaceL_eq_zero_iff {σHat σBar R lam : ℝ} (hHat : 0 < σHat)
    (hHatBar : σHat < σBar) (hR : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    0 < linearCoreRadius σHat σBar R lam ∧
    linearCoreRadius σHat σBar R lam < R ∧
    linearInterfaceL σHat σBar (linearCoreRadius σHat σBar R lam) R lam = 0 ∧
    ∀ ρ ∈ Ioo 0 R, linearInterfaceL σHat σBar ρ R lam = 0 ↔
      ρ = linearCoreRadius σHat σBar R lam := by
  have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
  have hroot : ∀ ρ > 0, ρ ≤ R →
      (lam = 0 → auxRadius (linearConsumption 1 0) 0 σHat σBar ρ 0 = R →
        linearInterfaceL σHat σBar ρ R 0 = 0) ∧
      (0 < lam →
        twoLayerRadius (linearConsumption 1 0) (linearConsumption lam 0) 0 σHat σBar ρ = R →
        linearInterfaceL σHat σBar ρ R lam = 0) := fun ρ hρ hρR ↦ by
    refine ⟨fun hl heq ↦ ?_, fun hl heq ↦ ?_⟩
    · subst hl
      have hv : auxProfile (linearConsumption 1 0) 0 σHat ρ 0
          (auxRadius (linearConsumption 1 0) 0 σHat σBar ρ 0) = σBar := by
        rw [auxProfile_def, auxRadius_def]
        exact shellIVP_shootRadius hf1 hHat hHatBar hρ.le (by positivity)
      rw [heq, (linear_shellProfile_eq hHat hρ le_rfl hlam1 hρR).2 rfl, linearShellExplicit_def]
        at hv
      have hv' : (σHat / R) * (Real.sinh (R - ρ) + ρ * Real.cosh (R - ρ)) = σBar := by
        simpa using hv
      rw [linearInterfaceL_def, Real.sqrt_zero, zero_mul, cothMul_zero, one_mul]
      have hR_pos := hρ.trans_le hρR
      field_simp [hHat.ne', hR_pos.ne'] at hv' ⊢
      linarith
    · have hA1 := conditionA1_linear hl hlam1 hHat.le
      have hv : proliferatingProfile (linearConsumption 1 0) (linearConsumption lam 0)
          0 σHat ρ R = σBar := by
        rw [← heq, proliferatingProfile_def, twoLayerRadius_def]
        exact shellIVP_shootRadius hf1 hHat hHatBar hρ.le (quiescentFlux_nonneg_of hA1 hHat ρ hρ.le)
      rw [(linear_shellProfile_eq hHat hρ hl.le hlam1 hρR).1 hl, linearShellExplicit_def] at hv
      rw [linearInterfaceL_def]
      have hR_pos := hρ.trans_le hρR
      field_simp [hHat.ne', hR_pos.ne'] at hv ⊢
      linarith
  have hanti := strictAntiOn_linearInterfaceL_rho (σHat := σHat) (σBar := σBar) (R := R) hlam0 hlam1
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hf_pos : (0 : ℝ) < (1 / 3 : ℝ) * linearConsumption 1 0 σHat := by
      rw [linearConsumption_apply]; positivity
    have hρ_pos := auxCoreRadius_pos_of_gt hf1 hHat hHatBar le_rfl hf_pos hR
    have hρ_lt := auxCoreRadius_lt_self hf1 hHat hHatBar le_rfl hf_pos hR.le
    have hReq := (auxRadius_auxCoreRadius hf1 hHat hHatBar le_rfl hf_pos hR.le).2
    have hL0 := (hroot _ hρ_pos hρ_lt.le).1 rfl hReq
    rw [← linearCoreRadius_zero] at hρ_pos hρ_lt hL0
    exact ⟨hρ_pos, hρ_lt, hL0, fun ρ hρ ↦ ⟨fun hL ↦ hanti.injOn hρ ⟨hρ_pos, hρ_lt⟩
      (hL.trans hL0.symm), fun h ↦ h ▸ hL0⟩⟩
  · have hA1 := conditionA1_linear hlam_pos hlam1 hHat.le
    have hρ_pos := twoLayerCoreRadius_pos_of_gt hA1 hHat hHatBar hR
    have hρ_lt := twoLayerCoreRadius_lt_self hA1 hHat hHatBar hR.le
    have hReq := (twoLayerRadius_twoLayerCoreRadius hA1 hHat hHatBar hR.le).2
    have hL0 := (hroot _ hρ_pos hρ_lt.le).2 hlam_pos hReq
    rw [← linearCoreRadius_of_pos hlam_pos] at hρ_pos hρ_lt hL0
    exact ⟨hρ_pos, hρ_lt, hL0, fun ρ hρ ↦ ⟨fun hL ↦ hanti.injOn hρ ⟨hρ_pos, hρ_lt⟩
      (hL.trans hL0.symm), fun h ↦ h ▸ hL0⟩⟩

/-- Continuity of `(R, λ) ↦ linearCoreRadius σHat σBar R lam` on `(R_c, +∞) × [0, 1]`. -/
theorem continuousOn_linearCoreRadius {σHat σBar : ℝ} (hHat : 0 < σHat) (hHatBar : σHat < σBar) :
    ContinuousOn (fun p : ℝ × ℝ ↦ linearCoreRadius σHat σBar p.1 p.2)
      (Ioi (criticalRadius (linearConsumption 1 0) 0 σHat σBar) ×ˢ Icc 0 1) := by
  intro ⟨R₀, lam₀⟩ ⟨hR₀, hlam₀⟩
  dsimp only at hR₀ hlam₀
  obtain ⟨hρ₀_pos, hρ₀_lt, hL₀, _⟩ :=
    linearInterfaceL_eq_zero_iff hHat hHatBar hR₀ hlam₀.1 hlam₀.2
  set ρ₀ := linearCoreRadius σHat σBar R₀ lam₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  set ρ₁ := max (ρ₀ / 2) (ρ₀ - ε / 2)
  set ρ₂ := min ((ρ₀ + R₀) / 2) (ρ₀ + ε / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_max_of_lt_left (half_pos hρ₀_pos)
  have hρ₁_lt : ρ₁ < ρ₀ := max_lt (half_lt_self hρ₀_pos) (by linarith)
  have hρ₀_lt_ρ₂ : ρ₀ < ρ₂ := lt_min (by linarith) (by linarith)
  have hρ₂_lt_R₀ : ρ₂ < R₀ := (min_le_left _ _).trans_lt (by linarith)
  have hanti₀ := strictAntiOn_linearInterfaceL_rho (σHat := σHat) (σBar := σBar) (R := R₀)
    hlam₀.1 hlam₀.2
  have hL₁_pos : 0 < linearInterfaceL σHat σBar ρ₁ R₀ lam₀ := by
    rw [← hL₀]; exact hanti₀ ⟨hρ₁_pos, hρ₁_lt.trans hρ₀_lt⟩ ⟨hρ₀_pos, hρ₀_lt⟩ hρ₁_lt
  have hL₂_neg : linearInterfaceL σHat σBar ρ₂ R₀ lam₀ < 0 := by
    rw [← hL₀]; exact hanti₀ ⟨hρ₀_pos, hρ₀_lt⟩ ⟨hρ₀_pos.trans hρ₀_lt_ρ₂, hρ₂_lt_R₀⟩ hρ₀_lt_ρ₂
  have hcL : ∀ ρ : ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ linearInterfaceL σHat σBar ρ p.1 p.2)
      (univ ×ˢ Ici 0 : Set (ℝ × ℝ)) := fun ρ ↦ by
    have hfn : (fun p : ℝ × ℝ ↦ linearInterfaceL σHat σBar ρ p.1 p.2) = fun p : ℝ × ℝ ↦
        cothMul (Real.sqrt p.2 * ρ) * Real.sinh (p.1 - ρ) +
          ρ * Real.cosh (p.1 - ρ) - (σBar / σHat) * p.1 := by
      ext p; rw [linearInterfaceL_def]
    rw [hfn]
    exact (((continuous_cothMul.comp (Real.continuous_sqrt.comp continuous_snd |>.mul
      continuous_const)).mul
      (Real.continuous_sinh.comp (continuous_fst.sub continuous_const)) |>.add
      (continuous_const.mul (Real.continuous_cosh.comp
        (continuous_fst.sub continuous_const))) |>.sub
      (continuous_const.mul continuous_fst))).continuousOn
  have hc1 := Metric.continuousWithinAt_iff.mp
    (hcL ρ₁ (R₀, lam₀) ⟨mem_univ _, hlam₀.1⟩) (linearInterfaceL σHat σBar ρ₁ R₀ lam₀) hL₁_pos
  have hc2 := Metric.continuousWithinAt_iff.mp
    (hcL ρ₂ (R₀, lam₀) ⟨mem_univ _, hlam₀.1⟩) (-linearInterfaceL σHat σBar ρ₂ R₀ lam₀)
    (neg_pos.mpr hL₂_neg)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hc1
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hc2
  set γ := min (R₀ - ρ₂) (min δ₁ δ₂)
  have hγ : 0 < γ := lt_min (sub_pos.mpr hρ₂_lt_R₀) (lt_min hδ₁ hδ₂)
  refine ⟨γ, hγ, fun ⟨R, lam⟩ ⟨hR, hlam⟩ hdist ↦ ?_⟩
  have hdist1 : dist (R, lam) (R₀, lam₀) < δ₁ :=
    hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist2 : dist (R, lam) (R₀, lam₀) < δ₂ :=
    hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hR_dist : |R - R₀| < R₀ - ρ₂ := by
    have h1 : dist R R₀ ≤ dist (R, lam) (R₀, lam₀) := by rw [Prod.dist_eq]; exact le_max_left _ _
    rw [← Real.dist_eq]
    exact (h1.trans_lt hdist).trans_le (min_le_left _ _)
  have hρ₂_lt_R : ρ₂ < R := by linarith [(abs_lt.mp hR_dist).1]
  have h1 : 0 < linearInterfaceL σHat σBar ρ₁ R lam := by
    have ha := hb₁ ⟨mem_univ _, hlam.1⟩ hdist1; rw [Real.dist_eq] at ha; linarith [(abs_lt.mp ha).1]
  have h2 : linearInterfaceL σHat σBar ρ₂ R lam < 0 := by
    have ha := hb₂ ⟨mem_univ _, hlam.1⟩ hdist2; rw [Real.dist_eq] at ha; linarith [(abs_lt.mp ha).2]
  have hc_ρ : ContinuousOn (fun ρ ↦ linearInterfaceL σHat σBar ρ R lam) (Icc ρ₁ ρ₂) := by
    have hfn : (fun ρ ↦ linearInterfaceL σHat σBar ρ R lam) = fun ρ ↦
        cothMul (Real.sqrt lam * ρ) * Real.sinh (R - ρ) +
          ρ * Real.cosh (R - ρ) - (σBar / σHat) * R := by
      ext ρ; rw [linearInterfaceL_def]
    rw [hfn]
    have hcont : Continuous (fun ρ : ℝ ↦
        cothMul (Real.sqrt lam * ρ) * Real.sinh (R - ρ) +
          ρ * Real.cosh (R - ρ) - (σBar / σHat) * R) :=
      (((continuous_cothMul.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).add
        (continuous_id.mul (Real.continuous_cosh.comp (continuous_const.sub continuous_id)))).sub
        continuous_const
    exact hcont.continuousOn
  obtain ⟨ρ', hρ'_mem, hρ'_eq⟩ := intermediate_value_Icc' (hρ₁_lt.trans hρ₀_lt_ρ₂).le hc_ρ
    ⟨h2.le, h1.le⟩
  have hρ'_Ioo : ρ' ∈ Ioo 0 R := ⟨hρ₁_pos.trans_le hρ'_mem.1, hρ'_mem.2.trans_lt hρ₂_lt_R⟩
  have heq : ρ' = linearCoreRadius σHat σBar R lam :=
    ((linearInterfaceL_eq_zero_iff hHat hHatBar hR hlam.1 hlam.2).2.2.2 ρ' hρ'_Ioo).mp hρ'_eq
  rw [← heq, Real.dist_eq]
  have hlo : ρ₀ - ε / 2 ≤ ρ' := (le_max_right _ _).trans hρ'_mem.1
  have hhi : ρ' ≤ ρ₀ + ε / 2 := hρ'_mem.2.trans (min_le_right _ _)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `(dandiao)_3` (`main.tex` L1960–1968): for `R > R_c` and `0 < λ ≤ 1`,
`ρ(R, ·)` has derivative `∂_λ ρ = -∂_λ L / ∂_ρ L > 0` (as `HasDerivWithinAt` on `Ioc 0 1`, and
full `HasDerivAt` for `λ ∈ (0, 1)`), and `(R, λ) ↦ ρ(R, λ)` has `HasFDerivWithinAt` on
`(R_c, +∞) × (0, 1]`. -/
theorem linearCoreRadius_hasFDerivWithinAt {σHat σBar R₀ lam₀ : ℝ}
    (hHat : 0 < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R₀)
    (hlam₀ : lam₀ ∈ Ioc 0 1) :
    let ρ₀ := linearCoreRadius σHat σBar R₀ lam₀
    let a := linearInterfaceL_dRho ρ₀ R₀ lam₀
    let dR := -(linearInterfaceL_dR σHat σBar ρ₀ R₀ lam₀ / a)
    let dlam := -(linearInterfaceL_dLam ρ₀ R₀ lam₀ / a)
    HasFDerivWithinAt (fun p : ℝ × ℝ ↦ linearCoreRadius σHat σBar p.1 p.2)
      (dR • ContinuousLinearMap.fst ℝ ℝ ℝ + dlam • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ioi (criticalRadius (linearConsumption 1 0) 0 σHat σBar) ×ˢ Ioc 0 1) (R₀, lam₀) ∧
    HasDerivWithinAt (fun lam ↦ linearCoreRadius σHat σBar R₀ lam) dlam (Ioc 0 1) lam₀ ∧
    0 < dlam ∧
    (lam₀ ∈ Ioo 0 1 →
      HasDerivAt (fun lam ↦ linearCoreRadius σHat σBar R₀ lam) dlam lam₀) := by
  dsimp only
  set Rc := criticalRadius (linearConsumption 1 0) 0 σHat σBar
  set S := Ioi Rc ×ˢ Ioc (0 : ℝ) 1
  obtain ⟨hρ₀_pos, hρ₀_lt, hL₀, _⟩ :=
    linearInterfaceL_eq_zero_iff hHat hHatBar hR₀ hlam₀.1.le hlam₀.2
  set ρ₀ := linearCoreRadius σHat σBar R₀ lam₀
  have ha_neg : linearInterfaceL_dRho ρ₀ R₀ lam₀ < 0 :=
    (linearInterfaceL_partials_sign hρ₀_pos hρ₀_lt).1 hlam₀.1.le hlam₀.2
  have hd_lam_pos : 0 < linearInterfaceL_dLam ρ₀ R₀ lam₀ :=
    (linearInterfaceL_partials_sign hρ₀_pos hρ₀_lt).2 hlam₀.1
  set D : ℝ × (ℝ × ℝ) →L[ℝ] ℝ :=
    (linearInterfaceL_dRho ρ₀ R₀ lam₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      ((linearInterfaceL_dR σHat σBar ρ₀ R₀ lam₀) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (linearInterfaceL_dLam ρ₀ R₀ lam₀) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hfd_L : HasFDerivAt
      (fun q : ℝ × (ℝ × ℝ) ↦ linearInterfaceL σHat σBar q.1 q.2.1 q.2.2) D (ρ₀, (R₀, lam₀)) :=
    linearInterfaceL_hasFDerivAt (σHat := σHat) (σBar := σBar) (R₀ := R₀) hρ₀_pos hlam₀.1
  have hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ linearCoreRadius σHat σBar p.1 p.2) S
      (R₀, lam₀) :=
    (continuousOn_linearCoreRadius hHat hHatBar (R₀, lam₀) ⟨hR₀, hlam₀.1.le, hlam₀.2⟩).mono
      (prod_mono_right Ioc_subset_Icc_self)
  have hzero : ∀ᶠ p in 𝓝[S] (R₀, lam₀),
      linearInterfaceL σHat σBar (linearCoreRadius σHat σBar p.1 p.2) p.1 p.2 = 0 := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (linearInterfaceL_eq_zero_iff hHat hHatBar hp.1 hp.2.1.le hp.2.2).2.2.1
  have hD_fst : D ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) = linearInterfaceL_dRho ρ₀ R₀ lam₀ := by simp [D]
  have ha_ne : D ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ≠ 0 := by rw [hD_fst]; exact ha_neg.ne
  have h_imp := hasFDerivWithinAt_implicit hfd_L hL₀ ha_ne rfl hcont hzero
  have h_imp' : HasFDerivWithinAt (fun p : ℝ × ℝ ↦ linearCoreRadius σHat σBar p.1 p.2)
      ((-(linearInterfaceL_dR σHat σBar ρ₀ R₀ lam₀ / linearInterfaceL_dRho ρ₀ R₀ lam₀)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-(linearInterfaceL_dLam ρ₀ R₀ lam₀ / linearInterfaceL_dRho ρ₀ R₀ lam₀)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) S (R₀, lam₀) := by
    refine h_imp.congr_fderiv (ContinuousLinearMap.ext fun ⟨dR, dlam⟩ ↦ ?_)
    simp [D, div_eq_mul_inv]
    ring
  have hdw_lam : HasDerivWithinAt (fun lam ↦ linearCoreRadius σHat σBar R₀ lam)
      (-(linearInterfaceL_dLam ρ₀ R₀ lam₀ / linearInterfaceL_dRho ρ₀ R₀ lam₀))
      (Ioc 0 1) lam₀ := by
    have h_line : HasDerivWithinAt (fun lam ↦ (R₀, lam)) ((0 : ℝ), (1 : ℝ)) (Ioc 0 1) lam₀ :=
      (hasDerivWithinAt_const lam₀ (Ioc 0 1) R₀).prodMk (hasDerivAt_id' lam₀).hasDerivWithinAt
    have hcomp := h_imp'.comp_hasDerivWithinAt lam₀ h_line (fun lam hlam ↦ ⟨hR₀, hlam⟩)
    simpa [Function.comp_def] using hcomp
  refine ⟨h_imp', hdw_lam, neg_pos.mpr (div_neg_of_pos_of_neg hd_lam_pos ha_neg),
    fun hIoo ↦ hdw_lam.hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hIoo) Ioo_subset_Ioc_self)⟩

/-- Derivative sign summary `(dandiao)` (`main.tex` L1960–1968): for `R > R_c` and `0 < λ ≤ 1`,
`∂_ρ L < 0`, `∂_λ L > 0`, and `∂_λ ρ = -∂_λ L / ∂_ρ L > 0`. -/
theorem dandiao_eq {σHat σBar R lam : ℝ} (hHat : 0 < σHat) (hHatBar : σHat < σBar)
    (hR : criticalRadius (linearConsumption 1 0) 0 σHat σBar < R) (hlam : lam ∈ Ioc 0 1) :
    let ρ := linearCoreRadius σHat σBar R lam
    linearInterfaceL_dRho ρ R lam < 0 ∧
    0 < linearInterfaceL_dLam ρ R lam ∧
    HasDerivWithinAt (fun lam' ↦ linearCoreRadius σHat σBar R lam')
      (-(linearInterfaceL_dLam ρ R lam / linearInterfaceL_dRho ρ R lam)) (Ioc 0 1) lam ∧
    0 < -(linearInterfaceL_dLam ρ R lam / linearInterfaceL_dRho ρ R lam) := by
  obtain ⟨hρ_pos, hρ_lt, _, _⟩ :=
    linearInterfaceL_eq_zero_iff hHat hHatBar hR hlam.1.le hlam.2
  obtain ⟨_, hdw, hpos, _⟩ := linearCoreRadius_hasFDerivWithinAt hHat hHatBar hR hlam
  exact ⟨(linearInterfaceL_partials_sign hρ_pos hρ_lt).1 hlam.1.le hlam.2,
    (linearInterfaceL_partials_sign hρ_pos hρ_lt).2 hlam.1, hdw, hpos⟩

end Papers.arxiv_2501_04212
