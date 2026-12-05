module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Summability.Convergence
public import Papers.arxiv_2501_18428.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Periodic Model, Modified Fejér–Cesàro Kernel, and Periodic Initial Data

This module formalizes Section 2 of `arXiv:2501.18428`:

1. The periodic cutoff slope `periodicSlopeLP` (`\label{def.LP}`), periodic initial data
   `periodicInitialData` (`\label{1.initperiod}`), periodic cutoff kernel `periodicKernel`,
   modified kernel `modifiedPeriodicKernel` (`\label{1.defKP}`), Cesàro–Fejér regularized
   kernel `cesaroKernel` / `cesaroRealKernel` (`\label{cesaro}`), and distributional periodic
   PDE predicate `IsDistributionalPeriodicSolution` (`\label{1.equPaux}`).
2. Proof that all Fourier coefficients of `cesaroKernel` are nonpositive real numbers
   (`fourierCoeff_cesaroKernel_im`, `fourierCoeff_cesaroKernel_re_nonpos`,
   `\label{fourier series of kpdelta negative}`).
3. Proof that `periodicInitialData` is continuous and satisfies `(H4)` with `P`-uniform `L^∞`,
   `L¹`, total-variation, and `L log L` bounds for `P ≥ 1`
   (`isPeriodicInitialDataH4_periodicInitialData`, `\label{lem.init.perio.to.nonperiod}`).

## Main declarations

* `periodicSlopeLP`, `periodicInitialData`, `periodicInitialDeriv`, `periodicKernel`,
  `kernelTailMass`, `modifiedPeriodicKernel`, `cesaroKernel`, `cesaroRealKernel`.
* `IsDistributionalPeriodicSolution`: distributional formulation of the periodic PDE.
* `fourierCoeff_cesaroKernel_im`, `fourierCoeff_cesaroKernel_re_nonpos`, `cesaroKernel_im_eq_zero`:
  nonpositive real Fourier coefficients of `σ_M^P`.
* `periodicInitialData_bound`, `periodicInitialData_l1_bound`, `periodicInitialData_llogL_bound`,
  `hasPeriodicWeakDeriv_periodicInitialData`, `isPeriodicInitialDataH4_periodicInitialData`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{def.LP}`, `\label{1.initperiod}`: `periodicSlopeLP`, `periodicInitialData`,
  `periodicInitialDeriv`.
* `\label{1.defKP}`, `\label{cesaro}`, `\label{1.equPaux}`: `periodicKernel`,
  `modifiedPeriodicKernel`, `cesaroKernel`, `cesaroRealKernel`,
  `IsDistributionalPeriodicSolution`.
* `\label{fourier series of kpdelta negative}`, `\label{auxcoeffFouriercesaro}`, `\label{2.aux}`:
  `fourierCoeff_cesaroKernel`, `fourierCoeff_modifiedPeriodicKernel_re_nonpos`,
  `fourierCoeff_cesaroKernel_im`, `fourierCoeff_cesaroKernel_re_nonpos`.
* `\label{lem.init.perio.to.nonperiod}`, `\label{estimationLinP}`, `\label{estimationL1P}`,
  `\label{estimationLlogLP}`: `periodicInitialData_bound`, `periodicInitialData_l1_bound`,
  `periodicInitialData_llogL_bound`, `hasPeriodicWeakDeriv_periodicInitialData`,
  `isPeriodicInitialDataH4_periodicInitialData`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Periodic Slope, Initial Data, and Modified Fejér–Cesàro Kernel -/

/-- Drift slope `L^P = (v₀ P - v₀ (-P)) / (2 * P)` (`\label{def.LP}`). -/
noncomputable def periodicSlopeLP (v₀ : ℝ → ℝ) (P : ℝ) : ℝ :=
  (v₀ P - v₀ (-P)) / (2 * P)

theorem periodicSlopeLP_def (v₀ : ℝ → ℝ) (P : ℝ) :
    periodicSlopeLP v₀ P = (v₀ P - v₀ (-P)) / (2 * P) := by rfl

theorem periodicSlopeLP_nonneg {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 0 < P) : 0 ≤ periodicSlopeLP v₀ P :=
  div_nonneg (sub_nonneg.2 (hv.mono (by linarith))) (by linarith)

theorem periodicSlopeLP_le {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 0 < P) : periodicSlopeLP v₀ P ≤ linftyNormReal v₀ / P := by
  rw [periodicSlopeLP_def, div_le_div_iff₀ (by linarith) hP]
  have h1 := (abs_le.1 (hv.abs_le P)).2
  have h2 := (abs_le.1 (hv.abs_le (-P))).1
  nlinarith

theorem mul_periodicSlopeLP_le {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 0 < P) : P * periodicSlopeLP v₀ P ≤ linftyNormReal v₀ := by
  have h := periodicSlopeLP_le hv hP
  calc P * periodicSlopeLP v₀ P ≤ P * (linftyNormReal v₀ / P) :=
        mul_le_mul_of_nonneg_left h hP.le
    _ = linftyNormReal v₀ := mul_div_cancel₀ _ hP.ne'

/-- `2 * P`-periodic initial datum `u^P_0` obtained by lifting `v₀ x - L^P x` from `[-P, P)`
(`\label{1.initperiod}`). -/
noncomputable def periodicInitialData (v₀ : ℝ → ℝ) (P : ℝ) : ℝ → ℝ :=
  if hP : 0 < P then
    let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
    fun x ↦ (AddCircle.liftIco (2 * P) (-P) (fun y ↦ v₀ y - periodicSlopeLP v₀ P * y))
      (x : AddCircle (2 * P))
  else fun _ ↦ 0

theorem periodicInitialData_def (v₀ : ℝ → ℝ) (P : ℝ) :
    periodicInitialData v₀ P =
      if hP : 0 < P then
        let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
        fun x : ℝ ↦ (AddCircle.liftIco (2 * P) (-P)
          (fun y ↦ v₀ y - periodicSlopeLP v₀ P * y)) (x : AddCircle (2 * P))
      else fun _ ↦ 0 := by rfl

theorem periodicInitialData_per (v₀ : ℝ → ℝ) {P : ℝ} (hP : 0 < P) (x : ℝ) :
    periodicInitialData v₀ P (x + 2 * P) = periodicInitialData v₀ P x := by
  simp only [periodicInitialData, dite_eq_left hP]
  have hcoe : ((x + 2 * P : ℝ) : AddCircle (2 * P)) = (x : AddCircle (2 * P)) := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [hcoe]

theorem periodicInitialData_eq_on_Ico (v₀ : ℝ → ℝ) {P : ℝ} (hP : 0 < P)
    {x : ℝ} (hx : x ∈ Ico (-P) P) :
    periodicInitialData v₀ P x = v₀ x - periodicSlopeLP v₀ P * x := by
  simp only [periodicInitialData, dite_eq_left hP]
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith [hx.2]⟩

theorem periodicInitialData_eq_at_P (v₀ : ℝ → ℝ) {P : ℝ} (hP : 0 < P) :
    periodicInitialData v₀ P P = periodicInitialData v₀ P (-P) := by
  have h := periodicInitialData_per v₀ hP (-P)
  rwa [show -P + 2 * P = P by ring] at h

theorem periodicInitialData_eq_on_Icc (v₀ : ℝ → ℝ) {P : ℝ} (hP : 0 < P)
    {x : ℝ} (hx : x ∈ Icc (-P) P) :
    periodicInitialData v₀ P x = v₀ x - periodicSlopeLP v₀ P * x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [periodicInitialData_eq_at_P v₀ hP,
      periodicInitialData_eq_on_Ico v₀ hP ⟨le_rfl, by linarith⟩, periodicSlopeLP_def]
    field_simp [hP.ne']
    ring
  · exact periodicInitialData_eq_on_Ico v₀ hP ⟨hx.1, hlt⟩

/-- `2 * P`-periodic derivative `∂_x u^P_0`, obtained by lifting `dv₀ x - L^P` from `[-P, P)`. -/
noncomputable def periodicInitialDeriv (v₀ dv₀ : ℝ → ℝ) (P : ℝ) : ℝ → ℝ :=
  if hP : 0 < P then
    let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
    fun x ↦ (AddCircle.liftIco (2 * P) (-P) (fun y ↦ dv₀ y - periodicSlopeLP v₀ P))
      (x : AddCircle (2 * P))
  else fun _ ↦ 0

theorem periodicInitialDeriv_def (v₀ dv₀ : ℝ → ℝ) (P : ℝ) :
    periodicInitialDeriv v₀ dv₀ P =
      if hP : 0 < P then
        let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
        fun x : ℝ ↦ (AddCircle.liftIco (2 * P) (-P)
          (fun y ↦ dv₀ y - periodicSlopeLP v₀ P)) (x : AddCircle (2 * P))
      else fun _ ↦ 0 := by rfl

theorem periodicInitialDeriv_per (v₀ dv₀ : ℝ → ℝ) {P : ℝ} (hP : 0 < P) (x : ℝ) :
    periodicInitialDeriv v₀ dv₀ P (x + 2 * P) = periodicInitialDeriv v₀ dv₀ P x := by
  simp only [periodicInitialDeriv, dite_eq_left hP]
  have hcoe : ((x + 2 * P : ℝ) : AddCircle (2 * P)) = (x : AddCircle (2 * P)) := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [hcoe]

theorem periodicInitialDeriv_eq_on_Ico (v₀ dv₀ : ℝ → ℝ) {P : ℝ} (hP : 0 < P)
    {x : ℝ} (hx : x ∈ Ico (-P) P) :
    periodicInitialDeriv v₀ dv₀ P x = dv₀ x - periodicSlopeLP v₀ P := by
  simp only [periodicInitialDeriv, dite_eq_left hP]
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith [hx.2]⟩

/-- `2 * P`-periodic extension `K^P` agreeing with `K` on `(-P, P]` (`\label{1.defKP}`). -/
noncomputable def periodicKernel (K : ℝ → ℝ) (P : ℝ) : AddCircle (2 * P) → ℂ :=
  if hP : 0 < P then
    let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
    AddCircle.liftIoc (2 * P) (-P) (fun x ↦ (K x : ℂ))
  else 0

theorem periodicKernel_def (K : ℝ → ℝ) (P : ℝ) :
    periodicKernel K P =
      if hP : 0 < P then
        let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
        AddCircle.liftIoc (2 * P) (-P) (fun x ↦ (K x : ℂ))
      else 0 := by rfl

theorem periodicKernel_coe_apply (K : ℝ → ℝ) {P : ℝ} (hP : 0 < P)
    {x : ℝ} (hx : x ∈ Ioc (-P) P) :
    periodicKernel K P (x : AddCircle (2 * P)) = (K x : ℂ) := by
  simp only [periodicKernel, dite_eq_left hP]
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  exact AddCircle.liftIoc_coe_apply ⟨hx.1, by linarith [hx.2]⟩

/-- Tail `L¹` mass `∫_{|x| ≥ P} |K(x)| dx`. -/
noncomputable def kernelTailMass (K : ℝ → ℝ) (P : ℝ) : ℝ :=
  ∫ x in {y : ℝ | P ≤ |y|}, |K x|

theorem kernelTailMass_def (K : ℝ → ℝ) (P : ℝ) :
    kernelTailMass K P = ∫ x in {y : ℝ | P ≤ |y|}, |K x| := by rfl

theorem kernelTailMass_nonneg (K : ℝ → ℝ) (P : ℝ) : 0 ≤ kernelTailMass K P :=
  setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable)
    fun _ _ ↦ abs_nonneg _

theorem kernelTailMass_le_l1NormReal {K : ℝ → ℝ} (hK : Integrable K volume) (P : ℝ) :
    kernelTailMass K P ≤ l1NormReal K := by
  rw [kernelTailMass_def, l1NormReal_def]
  exact setIntegral_le_integral hK.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- Modified `2 * P`-periodic kernel `K^P_M = K^P - (2 / P) * tailMass * F_{2M}`
(`\label{1.defKP}`). -/
noncomputable def modifiedPeriodicKernel (K : ℝ → ℝ) (P : ℝ) (M : ℕ) : AddCircle (2 * P) → ℂ :=
  fun x ↦ periodicKernel K P x -
    ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) x

theorem modifiedPeriodicKernel_def (K : ℝ → ℝ) (P : ℝ) (M : ℕ) :
    modifiedPeriodicKernel K P M = fun x ↦ periodicKernel K P x -
      ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) x := by rfl

/-- Haar-normalized Cesàro mean `σ_M^P = σ_M(K^P_M)` on `AddCircle (2 * P)` (`\label{cesaro}`):
matches `σ_M^P(x) = ∑_{|m| < M} (1 - |m| / M) c_m(K^P_M) e^{i π m x / P}`. -/
noncomputable def cesaroKernel (K : ℝ → ℝ) (P : ℝ) (M : ℕ) : AddCircle (2 * P) → ℂ :=
  fun x ↦ if hP : 0 < P then
    let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
    AddCircle.circleCesaroMean M (modifiedPeriodicKernel K P M) x
  else 0

theorem cesaroKernel_def (K : ℝ → ℝ) (P : ℝ) (M : ℕ) :
    cesaroKernel K P M = fun x ↦ if hP : 0 < P then
      let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
      AddCircle.circleCesaroMean M (modifiedPeriodicKernel K P M) x
    else 0 := by rfl

theorem cesaroKernel_apply_of_pos (K : ℝ → ℝ) {P : ℝ} [h2P : Fact (0 < 2 * P)] (M : ℕ)
    (x : AddCircle (2 * P)) :
    cesaroKernel K P M x = AddCircle.circleCesaroMean M (modifiedPeriodicKernel K P M) x := by
  have hP : 0 < P := by linarith [h2P.out]
  simp [cesaroKernel, hP]

theorem continuous_cesaroKernel (K : ℝ → ℝ) (P : ℝ) (M : ℕ) :
    Continuous (cesaroKernel K P M) := by
  by_cases hP : 0 < P
  · let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
    have hfun : cesaroKernel K P M = AddCircle.circleCesaroMean M (modifiedPeriodicKernel K P M) :=
      funext (cesaroKernel_apply_of_pos K M)
    rw [hfun]
    exact AddCircle.continuous_circleCesaroMean M (modifiedPeriodicKernel K P M)
  · have hfun : cesaroKernel K P M = 0 := by ext x; simp [cesaroKernel, hP]
    rw [hfun]; exact continuous_zero

/-- Real-valued `2 * P`-periodic Cesàro kernel `σ_M^P : ℝ → ℝ` (`\label{cesaro}`). -/
noncomputable def cesaroRealKernel (K : ℝ → ℝ) (P : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  (cesaroKernel K P M (x : AddCircle (2 * P))).re

theorem cesaroRealKernel_def (K : ℝ → ℝ) (P : ℝ) (M : ℕ) (x : ℝ) :
    cesaroRealKernel K P M x = (cesaroKernel K P M (x : AddCircle (2 * P))).re := by rfl

theorem cesaroRealKernel_per (K : ℝ → ℝ) {P : ℝ} (hP : 0 < P) (M : ℕ) (x : ℝ) :
    cesaroRealKernel K P M (x + 2 * P) = cesaroRealKernel K P M x := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  have hcoe : ((x + 2 * P : ℝ) : AddCircle (2 * P)) = (x : AddCircle (2 * P)) := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [cesaroRealKernel_def, cesaroRealKernel_def, cesaroKernel_apply_of_pos,
    cesaroKernel_apply_of_pos, hcoe]

theorem continuous_cesaroRealKernel (K : ℝ → ℝ) (P : ℝ) (M : ℕ) :
    Continuous (cesaroRealKernel K P M) :=
  Complex.continuous_re.comp ((continuous_cesaroKernel K P M).comp continuous_quotient_mk')

/-- Distributional solution of the periodic nonlocal PDE `\label{1.equPaux}`:
`∂_t u = (σ_M^P ∗ u) * (∂_x u + L^P)` in `𝓓'(I_P × (0, T))` with `u(·, 0) = u₀`. -/
structure IsDistributionalPeriodicSolution (P LP T : ℝ) (M : ℕ) (K u₀ : ℝ → ℝ)
    (u ux : ℝ × ℝ → ℝ) : Prop where
  init : ∀ x, u (x, 0) = u₀ x
  u_per : ∀ x t, u (x + 2 * P, t) = u (x, t)
  ux_per : ∀ x t, ux (x + 2 * P, t) = ux (x, t)
  u_int : IntegrableOn u (Ico (-P) P ×ˢ Ioo 0 T) volume
  ux_int : IntegrableOn ux (Ico (-P) P ×ˢ Ioo 0 T) volume
  weakDeriv_x : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    (∀ x t, φ (x + 2 * P, t) = φ (x, t)) →
    (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φ (x, t) = 0) →
    ∫ p in Ico (-P) P ×ˢ Ioo 0 T, u p * deriv (fun x ↦ φ (x, p.2)) p.1 =
      - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, ux p * φ p
  pde : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    (∀ x t, φ (x + 2 * P, t) = φ (x, t)) →
    (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φ (x, t) = 0) →
    - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, u p * deriv (fun t ↦ φ (p.1, t)) p.2 =
      ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        periodicConv P (cesaroRealKernel K P M) (fun y ↦ u (y, p.2)) p.1 *
          (ux p + LP) * φ p

/-! ### Lemma 1: Nonpositive Real Fourier Coefficients of `σ_M^P`
(`\label{fourier series of kpdelta negative}`) -/

theorem integrable_periodicKernel {K : ℝ → ℝ} (hK : Integrable K volume) {P : ℝ}
    [h2P : Fact (0 < 2 * P)] :
    Integrable (periodicKernel K P) AddCircle.haarAddCircle := by
  have hP : 0 < P := by linarith [h2P.out]
  rw [← MeasureTheory.memLp_one_iff_integrable, MeasureTheory.memLp_haarAddCircle_iff]
  have hfun : periodicKernel K P = AddCircle.liftIoc (2 * P) (-P) (fun x ↦ (K x : ℂ)) := by
    ext x; simp [periodicKernel, hP]
  rw [hfun]
  have h_ioc : MemLp (fun x ↦ (K x : ℂ)) 1 (volume.restrict (Ioc (-P) (-P + 2 * P))) :=
    (memLp_one_iff_integrable.2 hK.ofReal).restrict _
  exact MemLp.memLp_liftIoc h_ioc

theorem integrable_modifiedPeriodicKernel {K : ℝ → ℝ} (hK : Integrable K volume) {P : ℝ}
    [h2P : Fact (0 < 2 * P)] (M : ℕ) :
    Integrable (modifiedPeriodicKernel K P M) AddCircle.haarAddCircle :=
  (integrable_periodicKernel hK).sub
    ((continuous_const.mul
      (AddCircle.continuous_circleFejerKernel (2 * M))).integrable_of_hasCompactSupport
      (.of_compactSpace _))

private lemma fourierCoeff_periodicKernel {K : ℝ → ℝ} {P : ℝ} [h2P : Fact (0 < 2 * P)] (m : ℤ) :
    fourierCoeff (periodicKernel K P) m =
      ((2 * P)⁻¹ : ℂ) *
        ∫ x in (-P)..P, Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ) := by
  have hP : 0 < P := by linarith [h2P.out]
  have hfun : periodicKernel K P = AddCircle.liftIoc (2 * P) (-P) (fun x ↦ (K x : ℂ)) := by
    ext x; simp [periodicKernel, hP]
  rw [hfun, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  rw [show (-P + 2 * P - (-P) : ℝ) = 2 * P by ring, show (-P + 2 * P) = P by ring]
  simp only [smul_eq_mul, one_div]
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply]
  congr 2
  push_cast
  field_simp [hP.ne']

private lemma fourier_coe_eq_fourier_real (K : ℝ → ℝ) {P : ℝ} (hP : 0 < P) (m : ℤ) :
    𝓕 (fun x ↦ (K x : ℂ)) ((m : ℝ) / (2 * P)) =
      ∫ x : ℝ, Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  push_cast
  field_simp [hP.ne']

private lemma intervalIntegral_add_tail_eq_real_integral {g : ℝ → ℂ} (hg : Integrable g volume)
    {P : ℝ} (hP : 0 < P) :
    (∫ x : ℝ, g x) = (∫ x in (-P)..P, g x) + ∫ x in {y : ℝ | P ≤ |y|}, g x := by
  have hsplit := MeasureTheory.integral_add_compl (s := Ioc (-P) P) measurableSet_Ioc hg
  have hcompl_eq : (Ioc (-P) P)ᶜ ∪ {P} = {y : ℝ | P ≤ |y|} := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le,
      mem_singleton_iff, mem_ofPred_eq, le_abs]
    constructor
    · rintro ((hle | hgt) | rfl)
      · right; linarith
      · left; linarith
      · left; exact le_rfl
    · rintro (hge | hle)
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · right; rfl
        · left; right; exact hgt
      · left; left; linarith
  have hae_compl : (Ioc (-P) P)ᶜ =ᵐ[volume] {y : ℝ | P ≤ |y|} := by
    rw [← hcompl_eq]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (by simp))).symm
  have hinterval : (∫ x in Ioc (-P) P, g x) = ∫ x in (-P)..P, g x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
  rw [← hinterval, ← setIntegral_congr_set hae_compl]
  exact hsplit.symm

private lemma fourierCoeff_periodicKernel_eq_real {K : ℝ → ℝ} (hK : IsKernelH2 K)
    {P : ℝ} [h2P : Fact (0 < 2 * P)] (m : ℤ) :
    fourierCoeff (periodicKernel K P) m =
      (((2 * P)⁻¹ * ∫ x in (-P)..P, Real.cos (Real.pi * m * x / P) * K x : ℝ) : ℂ) := by
  have hP : 0 < P := by linarith [h2P.out]
  rw [fourierCoeff_periodicKernel m]
  have htrig : ∀ x : ℝ, Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ) =
      ((Real.cos (Real.pi * m * x / P) * K x : ℝ) : ℂ) -
        Complex.I * ((Real.sin (Real.pi * m * x / P) * K x : ℝ) : ℂ) := fun x ↦ by
    have hexp : (-Real.pi * Complex.I * m * x / P : ℂ) =
        ((-(Real.pi * m * x / P) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc_real : IntervalIntegrable (fun x ↦ Real.cos (Real.pi * m * x / P) * K x) volume (-P) P :=
    (hK.integrable.norm.mono'
      (((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable).mul
        hK.integrable.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.abs_cos_le_one _))).intervalIntegrable (a := -P) (b := P)
  have hs_real : IntervalIntegrable (fun x ↦ Real.sin (Real.pi * m * x / P) * K x) volume (-P) P :=
    (hK.integrable.norm.mono'
      (((Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable).mul
        hK.integrable.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.abs_sin_le_one _))).intervalIntegrable (a := -P) (b := P)
  have h_eq_c : ∫ x in (-P)..P, Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ) =
      ((∫ x in (-P)..P, Real.cos (Real.pi * m * x / P) * K x : ℝ) : ℂ) -
        Complex.I * ((∫ x in (-P)..P, Real.sin (Real.pi * m * x / P) * K x : ℝ) : ℂ) := by
    simp_rw [htrig]
    have hc_c : IntervalIntegrable (fun x ↦ ((Real.cos (Real.pi * m * x / P) * K x : ℝ) : ℂ))
        volume (-P) P := ⟨hc_real.1.ofReal, hc_real.2.ofReal⟩
    have hs_c : IntervalIntegrable (fun x ↦ ((Real.sin (Real.pi * m * x / P) * K x : ℝ) : ℂ))
        volume (-P) P := ⟨hs_real.1.ofReal, hs_real.2.ofReal⟩
    rw [intervalIntegral.integral_sub hc_c (hs_c.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have hodd : ∫ x in (-P)..P, Real.sin (Real.pi * m * x / P) * K x = 0 := by
    have hneg : ∫ x in (-P)..P, Real.sin (Real.pi * m * (-x) / P) * K (-x) =
        ∫ x in (-P)..P, Real.sin (Real.pi * m * x / P) * K x := by
      rw [intervalIntegral.integral_comp_neg (fun x ↦ Real.sin (Real.pi * m * x / P) * K x),
        neg_neg]
    have hneg2 : ∫ x in (-P)..P, Real.sin (Real.pi * m * (-x) / P) * K (-x) =
        - ∫ x in (-P)..P, Real.sin (Real.pi * m * x / P) * K x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show Real.pi * m * (-x) / P = -(Real.pi * m * x / P) by ring, Real.sin_neg, hK.even x]
      ring
    linarith
  rw [h_eq_c, hodd, Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Exact Fourier coefficients of `cesaroKernel K P M` (`\label{auxcoeffFouriercesaro}`):
for `|m| < M`, `fourierCoeff (cesaroKernel K P M) m = (1 - |m| / M) * fourierCoeff (K^P_M) m`,
and `0` for `|m| ≥ M`. -/
theorem fourierCoeff_cesaroKernel {K : ℝ → ℝ} (_hK : Integrable K volume) {P : ℝ}
    [h2P : Fact (0 < 2 * P)] (M : ℕ) (m : ℤ) :
    fourierCoeff (cesaroKernel K P M) m =
      if m ∈ Finset.Ioo (-(M : ℤ)) M then
        ((1 - |(m : ℝ)| / M : ℝ) : ℂ) * fourierCoeff (modifiedPeriodicKernel K P M) m
      else 0 := by
  have hfun : cesaroKernel K P M = AddCircle.circleCesaroMean M (modifiedPeriodicKernel K P M) :=
    funext (cesaroKernel_apply_of_pos K M)
  rw [hfun]
  have hcesaro : AddCircle.circleCesaroMean M (modifiedPeriodicKernel K P M) =
      ∑ k ∈ Finset.Ioo (-(M : ℤ)) M, fun x : AddCircle (2 * P) ↦
        ((1 - |(k : ℝ)| / M : ℝ) : ℂ) * fourier k x *
          fourierCoeff (modifiedPeriodicKernel K P M) k := by
    ext x
    rw [AddCircle.circleCesaroMean_eq_sum]
    simp only [Finset.sum_apply, smul_eq_mul, mul_assoc]
  rw [hcesaro]
  have hint : ∀ k ∈ Finset.Ioo (-(M : ℤ)) M,
      Integrable (fun x : AddCircle (2 * P) ↦
        ((1 - |(k : ℝ)| / M : ℝ) : ℂ) * fourier k x *
          fourierCoeff (modifiedPeriodicKernel K P M) k)
        AddCircle.haarAddCircle :=
    fun k _ ↦ ((continuous_const.mul (fourier k).continuous).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [congr_fun (fourierCoeff.sum (Finset.Ioo (-(M : ℤ)) M) _ hint) m, Finset.sum_apply]
  have hterm : ∀ k ∈ Finset.Ioo (-(M : ℤ)) M,
      fourierCoeff (fun x : AddCircle (2 * P) ↦
        ((1 - |(k : ℝ)| / M : ℝ) : ℂ) * fourier k x *
          fourierCoeff (modifiedPeriodicKernel K P M) k) m =
      if m = k then
        ((1 - |(k : ℝ)| / M : ℝ) : ℂ) * fourierCoeff (modifiedPeriodicKernel K P M) k
      else 0 := by
    intro k _
    have hre : (fun x : AddCircle (2 * P) ↦
        ((1 - |(k : ℝ)| / M : ℝ) : ℂ) * fourier k x *
          fourierCoeff (modifiedPeriodicKernel K P M) k) =
        fun x ↦ (((1 - |(k : ℝ)| / M : ℝ) : ℂ) *
          fourierCoeff (modifiedPeriodicKernel K P M) k) * fourier k x := by
      ext x; ring
    rw [hre, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
    split_ifs with h <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ Finset.Ioo (-(M : ℤ)) M
  · rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkm) (fun h ↦ absurd hm h)]
    simp [hm]
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      simp [show m ≠ k from fun h ↦ hm (h ▸ hk)]]
    simp [hm]

/-- Fourier coefficients of `modifiedPeriodicKernel K P M` for `|m| < M` are real and
nonpositive (`\label{2.aux}`). -/
theorem fourierCoeff_modifiedPeriodicKernel_re_nonpos {K : ℝ → ℝ} (hK : IsKernelH2 K)
    {P : ℝ} [h2P : Fact (0 < 2 * P)] {M : ℕ} {m : ℤ} (hm : m ∈ Finset.Ioo (-(M : ℤ)) M) :
    (fourierCoeff (modifiedPeriodicKernel K P M) m).im = 0 ∧
      (fourierCoeff (modifiedPeriodicKernel K P M) m).re ≤ 0 := by
  have hP : 0 < P := by linarith [h2P.out]
  have hM0 : 0 < 2 * M := by rw [Finset.mem_Ioo] at hm; omega
  have hk1 : Integrable (periodicKernel K P) AddCircle.haarAddCircle :=
    integrable_periodicKernel hK.integrable
  have hk2 : Integrable (fun x : AddCircle (2 * P) ↦
      ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) x)
      AddCircle.haarAddCircle :=
    (continuous_const.mul
      (AddCircle.continuous_circleFejerKernel (2 * M))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hdiff : fourierCoeff (modifiedPeriodicKernel K P M) m =
      fourierCoeff (periodicKernel K P) m -
        ((2 / P * kernelTailMass K P : ℝ) : ℂ) *
          fourierCoeff (AddCircle.circleFejerKernel (T := 2 * P) (2 * M)) m := by
    have hadd := congr_fun (fourierCoeff.add hk1 hk2.neg) m
    have hneg : fourierCoeff (-fun x : AddCircle (2 * P) ↦
        ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) x) m =
        -(((2 / P * kernelTailMass K P : ℝ) : ℂ) *
          fourierCoeff (AddCircle.circleFejerKernel (T := 2 * P) (2 * M)) m) := by
      have h1 : (-fun x : AddCircle (2 * P) ↦
          ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) x) =
          fun x ↦ (-((2 / P * kernelTailMass K P : ℝ) : ℂ)) *
            AddCircle.circleFejerKernel (2 * M) x := by ext x; dsimp; ring
      rw [h1, fourierCoeff.const_mul]; ring
    change fourierCoeff (periodicKernel K P +
      -(fun x : AddCircle (2 * P) ↦ ((2 / P * kernelTailMass K P : ℝ) : ℂ) *
        AddCircle.circleFejerKernel (2 * M) x)) m = _
    rw [hadd, Pi.add_apply, hneg, sub_eq_add_neg]
  rw [hdiff, AddCircle.fourierCoeff_circleFejerKernel hM0 m,
    fourierCoeff_periodicKernel_eq_real hK m]
  have hm_abs : |(m : ℝ)| / (2 * M : ℕ) ≤ 1 / 2 := by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    rw [Finset.mem_Ioo] at hm
    have h1 : |(m : ℝ)| ≤ M := abs_le.2 ⟨by exact_mod_cast hm.1.le, by exact_mod_cast hm.2.le⟩
    rw [Nat.cast_mul, Nat.cast_two, div_le_iff₀ (by positivity)]
    linarith
  have hfejer_ge : (1 / 2 : ℝ) ≤ max 0 (1 - |(m : ℝ)| / ((2 * M : ℕ) : ℝ)) :=
    (by linarith : (1 / 2 : ℝ) ≤ 1 - |(m : ℝ)| / (2 * M : ℕ)).trans (le_max_right _ _)
  refine ⟨by simp, ?_⟩
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  have hcos_fourier : (∫ x in (-P)..P, Real.cos (Real.pi * m * x / P) * K x) ≤
      (𝓕 (fun x ↦ (K x : ℂ)) ((m : ℝ) / (2 * P))).re + kernelTailMass K P := by
    have hg_int : Integrable (fun x : ℝ ↦
        Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ)) volume := by
      have heq : (fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ)) =
          fun x ↦ Real.fourierChar (-(inner ℝ x ((m : ℝ) / (2 * P)))) • (K x : ℂ) := by
        ext x; rw [Circle.smul_def, Real.fourierChar_apply]
        rw [show inner ℝ x ((m : ℝ) / (2 * P)) = x * ((m : ℝ) / (2 * P)) by simp [mul_comm]]
        congr 2; push_cast; field_simp [hP.ne']
      rw [heq]
      have hKc : Integrable (fun x ↦ (K x : ℂ)) volume := hK.integrable.ofReal
      exact (Real.fourierIntegral_convergent_iff ((m : ℝ) / (2 * P))).2 hKc
    have hsplit := intervalIntegral_add_tail_eq_real_integral hg_int hP
    rw [← fourier_coe_eq_fourier_real K hP m] at hsplit
    have hsplit_re := congrArg Complex.re hsplit
    have hI_re : (∫ x in (-P)..P, Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ)).re =
        ∫ x in (-P)..P, Real.cos (Real.pi * m * x / P) * K x := by
      have hc : (∫ x in (-P)..P, Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ)) =
          ((∫ x in (-P)..P, Real.cos (Real.pi * m * x / P) * K x : ℝ) : ℂ) := by
        have hmul := (fourierCoeff_periodicKernel (K := K) (P := P) m).symm.trans
          (fourierCoeff_periodicKernel_eq_real hK m)
        have hinv_ne : (((2 * P)⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (inv_ne_zero (by linarith))
        apply mul_left_cancel₀ hinv_ne
        simpa [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using hmul
      rw [hc, Complex.ofReal_re]
    have htail_re : |(∫ x in {y : ℝ | P ≤ |y|},
        Complex.exp (-Real.pi * Complex.I * m * x / P) * (K x : ℂ)).re| ≤
        kernelTailMass K P := by
      refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
      refine setIntegral_congr_fun (measurableSet_le measurable_const continuous_abs.measurable)
        fun x _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hre_exp : (-Real.pi * Complex.I * m * x / P : ℂ).re = 0 := by
        have : (-Real.pi * Complex.I * m * x / P : ℂ) =
            ((-Real.pi * m * x / P : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [Complex.norm_exp, hre_exp, Real.exp_zero, one_mul]
    rw [Complex.add_re, hI_re] at hsplit_re
    linarith [(abs_le.1 htail_re).1]
  have hf_le0 : (𝓕 (fun x ↦ (K x : ℂ)) ((m : ℝ) / (2 * P))).re ≤ 0 := by
    by_cases hm0 : m = 0
    · subst hm0; simp only [Int.cast_zero, zero_div, Real.fourier_real_eq_integral_exp_smul,
        mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, smul_eq_mul, one_mul]
      rw [integral_complex_ofReal, Complex.ofReal_re, hK.integral_zero]
    · exact hK.fourier_re_nonpos _ (div_ne_zero (Int.cast_ne_zero.2 hm0) (by linarith))
  have hcos_le : (∫ x in (-P)..P, Real.cos (Real.pi * m * x / P) * K x) ≤ kernelTailMass K P :=
    hcos_fourier.trans (by linarith)
  have hterm1 : (2 * P)⁻¹ * ∫ x in (-P)..P, Real.cos (Real.pi * m * x / P) * K x ≤
      (2 * P)⁻¹ * kernelTailMass K P :=
    mul_le_mul_of_nonneg_left hcos_le (inv_nonneg.2 (by linarith))
  have hterm2 : (2 * P)⁻¹ * (2 * kernelTailMass K P) ≤
      (2 / P * kernelTailMass K P) * max 0 (1 - |(m : ℝ)| / ((2 * M : ℕ) : ℝ)) := by
    have hcoeff : (2 / P * kernelTailMass K P) * (1 / 2 : ℝ) =
        (2 * P)⁻¹ * (2 * kernelTailMass K P) := by field_simp [hP.ne']
    rw [← hcoeff]
    exact mul_le_mul_of_nonneg_left hfejer_ge (mul_nonneg (div_nonneg zero_le_two hP.le)
      (kernelTailMass_nonneg K P))
  have htail_eq : (2 * P)⁻¹ * (2 * kernelTailMass K P) =
      2 * ((2 * P)⁻¹ * kernelTailMass K P) := by ring
  rw [htail_eq] at hterm2
  have hnonneg_t : 0 ≤ (2 * P)⁻¹ * kernelTailMass K P :=
    mul_nonneg (inv_nonneg.2 (by linarith)) (kernelTailMass_nonneg K P)
  linarith

/-- Imaginary part of every Fourier coefficient of `cesaroKernel K P M` vanishes under `(H2)`
(`\label{fourier series of kpdelta negative}`). -/
theorem fourierCoeff_cesaroKernel_im {K : ℝ → ℝ} (hK : IsKernelH2 K) {P : ℝ}
    [Fact (0 < 2 * P)] (M : ℕ) (m : ℤ) :
    (fourierCoeff (cesaroKernel K P M) m).im = 0 := by
  rw [fourierCoeff_cesaroKernel hK.integrable M m]
  split_ifs with hm
  · simp [(fourierCoeff_modifiedPeriodicKernel_re_nonpos hK hm).1]
  · simp

/-- Real part of every Fourier coefficient of `cesaroKernel K P M` is nonpositive under `(H2)`
(`\label{fourier series of kpdelta negative}`). -/
theorem fourierCoeff_cesaroKernel_re_nonpos {K : ℝ → ℝ} (hK : IsKernelH2 K) {P : ℝ}
    [Fact (0 < 2 * P)] (M : ℕ) (m : ℤ) :
    (fourierCoeff (cesaroKernel K P M) m).re ≤ 0 := by
  rw [fourierCoeff_cesaroKernel hK.integrable M m]
  split_ifs with hm
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hm' := Finset.mem_Ioo.1 hm
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h1 : |(m : ℝ)| ≤ M :=
      abs_le.2 ⟨by exact_mod_cast hm'.1.le, by exact_mod_cast hm'.2.le⟩
    have hw : 0 ≤ 1 - |(m : ℝ)| / M := sub_nonneg.2 ((div_le_one hM_pos).2 h1)
    exact mul_nonpos_of_nonneg_of_nonpos hw
      (fourierCoeff_modifiedPeriodicKernel_re_nonpos hK hm).2
  · simp

/-- `cesaroKernel K P M x` is purely real (`im = 0`) everywhere on `AddCircle (2 * P)` under
`(H2)`. -/
theorem cesaroKernel_im_eq_zero {K : ℝ → ℝ} (hK : IsKernelH2 K) {P : ℝ} (hP : 0 < P)
    (M : ℕ) (x : AddCircle (2 * P)) :
    (cesaroKernel K P M x).im = 0 := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  rw [cesaroKernel_apply_of_pos K M x, AddCircle.circleCesaroMean_eq_sum]
  have hconj : starRingEnd ℂ (∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
      ((1 - |(k : ℝ)| / M : ℝ) : ℂ) •
        (fourier k x • fourierCoeff (modifiedPeriodicKernel K P M) k)) =
      ∑ k ∈ Finset.Ioo (-(M : ℤ)) M, ((1 - |(k : ℝ)| / M : ℝ) : ℂ) •
        (fourier k x • fourierCoeff (modifiedPeriodicKernel K P M) k) := by
    have hcoeff_even : ∀ k ∈ Finset.Ioo (-(M : ℤ)) M,
        fourierCoeff (modifiedPeriodicKernel K P M) (-k) =
          fourierCoeff (modifiedPeriodicKernel K P M) k := by
      intro k hk
      have hfejer : fourierCoeff (AddCircle.circleFejerKernel (T := 2 * P) (2 * M)) (-k) =
          fourierCoeff (AddCircle.circleFejerKernel (T := 2 * P) (2 * M)) k := by
        have hM0 : 0 < 2 * M := by rw [Finset.mem_Ioo] at hk; omega
        simp [AddCircle.fourierCoeff_circleFejerKernel hM0]
      have h_pk : fourierCoeff (periodicKernel K P) (-k) =
          fourierCoeff (periodicKernel K P) k := by
        rw [fourierCoeff_periodicKernel_eq_real hK (-k),
          fourierCoeff_periodicKernel_eq_real hK k]
        congr 2; refine intervalIntegral.integral_congr fun y _ ↦ ?_
        push_cast
        rw [show Real.pi * (-k : ℝ) * y / P = -(Real.pi * k * y / P) by ring, Real.cos_neg]
      have hdiff : ∀ m : ℤ, fourierCoeff (modifiedPeriodicKernel K P M) m =
          fourierCoeff (periodicKernel K P) m -
            ((2 / P * kernelTailMass K P : ℝ) : ℂ) *
              fourierCoeff (AddCircle.circleFejerKernel (T := 2 * P) (2 * M)) m := by
        intro m
        have hk1 := integrable_periodicKernel (P := P) hK.integrable
        have hk2 : Integrable (fun z : AddCircle (2 * P) ↦
            ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) z)
            AddCircle.haarAddCircle :=
          (continuous_const.mul
            (AddCircle.continuous_circleFejerKernel (2 * M))).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        have hadd := congr_fun (fourierCoeff.add hk1 hk2.neg) m
        have hneg : fourierCoeff (-fun z : AddCircle (2 * P) ↦
            ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) z) m =
            -(((2 / P * kernelTailMass K P : ℝ) : ℂ) *
              fourierCoeff (AddCircle.circleFejerKernel (T := 2 * P) (2 * M)) m) := by
          have h1 : (-fun z : AddCircle (2 * P) ↦
              ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) z) =
              fun z ↦ (-((2 / P * kernelTailMass K P : ℝ) : ℂ)) *
                AddCircle.circleFejerKernel (2 * M) z := by ext z; dsimp; ring
          rw [h1, fourierCoeff.const_mul]; ring
        change fourierCoeff (periodicKernel K P +
          -(fun z : AddCircle (2 * P) ↦ ((2 / P * kernelTailMass K P : ℝ) : ℂ) *
            AddCircle.circleFejerKernel (2 * M) z)) m = _
        rw [hadd, Pi.add_apply, hneg, sub_eq_add_neg]
      rw [hdiff (-k), hdiff k, h_pk, hfejer]
    rw [map_sum]
    refine Finset.sum_nbij (fun k ↦ -k)
      (fun k hk ↦ by rw [Finset.mem_Ioo] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.1 h)
      (fun k hk ↦ ⟨-k, by rw [Finset.mem_coe, Finset.mem_Ioo] at hk ⊢; omega, neg_neg k⟩)
      fun k hk ↦ ?_
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, abs_neg, Int.cast_neg, ← fourier_neg]
    have hcoeff_conj : starRingEnd ℂ (fourierCoeff (modifiedPeriodicKernel K P M) k) =
        fourierCoeff (modifiedPeriodicKernel K P M) k :=
      Complex.conj_eq_iff_im.2 (fourierCoeff_modifiedPeriodicKernel_re_nonpos hK hk).1
    rw [hcoeff_conj, hcoeff_even k hk]
  exact Complex.conj_eq_iff_im.1 hconj

theorem ofReal_cesaroRealKernel {K : ℝ → ℝ} (hK : IsKernelH2 K) {P : ℝ} (hP : 0 < P)
    (M : ℕ) (x : ℝ) :
    ((cesaroRealKernel K P M x : ℝ) : ℂ) = cesaroKernel K P M (x : AddCircle (2 * P)) := by
  apply Complex.ext
  · simp [cesaroRealKernel_def]
  · simp [cesaroKernel_im_eq_zero hK hP M]

/-! ### Lemma 2: Uniform `(H4)` Bounds for `periodicInitialData`
(`\label{lem.init.perio.to.nonperiod}`) -/

/-- `L^∞` bound `\label{estimationLinP}`: `|u^P_0 x| ≤ 2 * linftyNormReal v₀` for `P > 0`, and
`linftyNormPer P (periodicInitialData v₀ P) ≤ 2 * linftyNormReal v₀`. -/
theorem periodicInitialData_bound {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 0 < P) (x : ℝ) :
    |periodicInitialData v₀ P x| ≤ 2 * linftyNormReal v₀ := by
  have h2P : 0 < 2 * P := by linarith
  rcases (existsUnique_add_zsmul_mem_Ico h2P x (-P)).exists with ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  set y : ℝ := x + (k : ℝ) * (2 * P)
  have hy : y ∈ Ico (-P) P := ⟨hk.1, by linarith [hk.2]⟩
  have hshift := Function.Periodic.int_mul (periodicInitialData_per v₀ hP) k x
  rw [← hshift, periodicInitialData_eq_on_Ico v₀ hP hy]
  have hy_abs : |y| ≤ P := abs_le.2 ⟨hy.1, hy.2.le⟩
  have h1 := hv.abs_le y
  have h2 : |periodicSlopeLP v₀ P * y| ≤ linftyNormReal v₀ := by
    rw [abs_mul, abs_of_nonneg (periodicSlopeLP_nonneg hv hP)]
    exact (mul_le_mul_of_nonneg_left hy_abs (periodicSlopeLP_nonneg hv hP)).trans
      (by rw [mul_comm]; exact mul_periodicSlopeLP_le hv hP)
  exact (abs_sub _ _).trans (by linarith)

/-- Global continuity of `periodicInitialData v₀ P` on `ℝ` from `(H1)` and `0 < P`. -/
theorem continuous_periodicInitialData {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 0 < P) :
    Continuous (periodicInitialData v₀ P) := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  let f : ℝ → ℝ := fun y ↦ v₀ y - periodicSlopeLP v₀ P * y
  have hfun : periodicInitialData v₀ P = fun x : ℝ ↦
      AddCircle.liftIco (2 * P) (-P) f (x : AddCircle (2 * P)) := by
    ext x; simp [periodicInitialData, hP, f]
  rw [hfun]
  have h_end : f (-P) = f (-P + 2 * P) := by
    dsimp only [f]
    rw [show -P + 2 * P = P by ring, periodicSlopeLP_def]
    field_simp [hP.ne']
    ring
  refine (AddCircle.liftIco_continuous (p := 2 * P) (a := -P) (f := f) h_end ?_).comp
    continuous_quotient_mk'
  exact (hv.continuous.sub (continuous_const.mul continuous_id)).continuousOn

/-- Monotonicity of `x ↦ u^P_0 x + L^P x` on `[-P, P)` (`\label{lem.init.perio.to.nonperiod}`). -/
theorem periodicInitialData_monotoneOn {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 0 < P) :
    MonotoneOn (fun x ↦ periodicInitialData v₀ P x + periodicSlopeLP v₀ P * x) (Ico (-P) P) := by
  intro x hx y hy hxy
  dsimp only
  rw [periodicInitialData_eq_on_Ico v₀ hP hx, periodicInitialData_eq_on_Ico v₀ hP hy]
  linarith [hv.mono hxy]

/-- Uniform `L¹(I_P)` bound `\label{estimationL1P}` on `∂_x u^P_0`:
`∫_{[-P, P)} |dv₀ - L^P| ≤ 4 * linftyNormReal v₀`. -/
theorem periodicInitialData_l1_bound {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 0 < P) :
    ∫ x in Ico (-P) P, |periodicInitialDeriv v₀ dv₀ P x| ≤ 4 * linftyNormReal v₀ := by
  have hcongr : EqOn (fun x ↦ |periodicInitialDeriv v₀ dv₀ P x|)
      (fun x ↦ |dv₀ x - periodicSlopeLP v₀ P|) (Ico (-P) P) := fun x hx ↦ by
    dsimp only
    rw [periodicInitialDeriv_eq_on_Ico v₀ dv₀ hP hx]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr]
  have hint_dv : IntegrableOn dv₀ (Ico (-P) P) volume := hv.dv_l1.integrableOn
  have hint_c : IntegrableOn (fun _ : ℝ ↦ periodicSlopeLP v₀ P) (Ico (-P) P) volume :=
    integrableOn_const (by simp [Real.volume_Ico])
  refine (setIntegral_mono (hint_dv.sub hint_c).abs (hint_dv.abs.add hint_c.abs)
    fun x ↦ abs_sub _ _).trans ?_
  change (∫ x in Ico (-P) P, (|dv₀ x| + |periodicSlopeLP v₀ P|)) ≤ 4 * linftyNormReal v₀
  rw [integral_add hint_dv.abs hint_c.abs]
  have hdv_le : ∫ x in Ico (-P) P, |dv₀ x| ≤ 2 * linftyNormReal v₀ :=
    (setIntegral_le_integral hv.dv_l1.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
      hv.integral_abs_dv_le
  have hc_val : ∫ _ in Ico (-P) P, |periodicSlopeLP v₀ P| = 2 * P * periodicSlopeLP v₀ P := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith), abs_of_nonneg (periodicSlopeLP_nonneg hv hP)]
    ring
  rw [hc_val]
  linarith [mul_periodicSlopeLP_le hv hP]

/-- Uniform `L log L(I_P)` bound `\label{estimationLlogLP}` on `∂_x u^P_0` for `P ≥ 1`. -/
theorem periodicInitialData_llogL_bound {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 1 ≤ P) :
    MemLlogL (periodicInitialDeriv v₀ dv₀ P) (volume.restrict (Ico (-P) P)) ∧
      llogLNorm (periodicInitialDeriv v₀ dv₀ P) (volume.restrict (Ico (-P) P)) ≤
        llogLNorm dv₀ volume +
          linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹) := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let μP : Measure ℝ := volume.restrict (Ico (-P) P)
  have hfin : IsFiniteMeasure μP := ⟨by simp⟩
  have hcongr : periodicInitialDeriv v₀ dv₀ P =ᵐ[μP]
      (fun x ↦ dv₀ x - periodicSlopeLP v₀ P) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact periodicInitialDeriv_eq_on_Ico v₀ dv₀ hP0 hx
  obtain ⟨hdv_mem, hdv_norm⟩ := memLlogL_mono_measure Measure.restrict_le_self hv.dv_llogL
  have h1_mem : MemLlogL (fun _ : ℝ ↦ (1 : ℝ)) μP :=
    (integrable_entropyF_iff_memLlogL (integrable_const 1)
      (Eventually.of_forall fun _ ↦ zero_le_one)).1 (integrable_const _)
  set LP : ℝ := periodicSlopeLP v₀ P
  have hLP_nn : 0 ≤ LP := periodicSlopeLP_nonneg hv hP0
  have hc_mem : MemLlogL (fun _ : ℝ ↦ -LP) μP := by
    have hsm : (fun _ : ℝ ↦ -LP) = (-LP) • (fun _ : ℝ ↦ (1 : ℝ)) := funext fun _ ↦ by simp
    rw [hsm]
    exact memLlogL_iff.2 (MemOrlicz.const_smul isYoungFunction_zygmundYoung (-LP)
      (memLlogL_iff.1 h1_mem))
  have hsub_add : (fun x ↦ dv₀ x - LP) = dv₀ + (fun _ ↦ -LP) :=
    funext fun x ↦ by simp only [Pi.add_apply]; ring
  have hsub_mem : MemLlogL (fun x ↦ dv₀ x - LP) μP := by
    rw [hsub_add]
    exact memLlogL_iff.2 (MemOrlicz.add isYoungFunction_zygmundYoung
      (memLlogL_iff.1 hdv_mem) (memLlogL_iff.1 hc_mem))
  have hper_mem : MemLlogL (periodicInitialDeriv v₀ dv₀ P) μP :=
    memLlogL_iff.2 (MemOrlicz.congr_ae (memLlogL_iff.1 hsub_mem) hcongr.symm)
  refine ⟨hper_mem, ?_⟩
  rw [llogLNorm_congr_ae hcongr, hsub_add]
  have htri := llogLNorm_add_le hdv_mem hc_mem
  have hscale : llogLNorm (fun _ : ℝ ↦ -LP) μP = LP * llogLNorm (fun _ : ℝ ↦ (1 : ℝ)) μP := by
    have hsm : (fun _ : ℝ ↦ -LP) = (-LP) • (fun _ : ℝ ↦ (1 : ℝ)) := funext fun _ ↦ by simp
    rw [hsm, llogLNorm_const_smul, abs_neg, abs_of_nonneg hLP_nn]
  have h1_le := llogLNorm_const_one_Ico_le hP0.le
  have hP_le : LP ≤ linftyNormReal v₀ :=
    (periodicSlopeLP_le hv hP0).trans (div_le_self (linftyNormReal_nonneg v₀) hP)
  have hP_mul : LP * P ≤ linftyNormReal v₀ := by rw [mul_comm]; exact mul_periodicSlopeLP_le hv hP0
  have hconst_le : LP * llogLNorm (fun _ : ℝ ↦ (1 : ℝ)) μP ≤
      linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_left h1_le hLP_nn
    have hc1 : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
    have hc2 : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.2 (Real.exp_pos 1).le
    calc LP * llogLNorm (fun _ : ℝ ↦ (1 : ℝ)) μP
        ≤ LP + 2 * (LP * P) * Real.log (1 + Real.exp 2) + 2 * (LP * P) * (Real.exp 1)⁻¹ := by
          linarith
      _ ≤ linftyNormReal v₀ + 2 * linftyNormReal v₀ * Real.log (1 + Real.exp 2) +
            2 * linftyNormReal v₀ * (Real.exp 1)⁻¹ := by gcongr
      _ = linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹) := by ring
  linarith [htri, hscale, hdv_norm, hconst_le]

/-- Periodic weak derivative for `periodicInitialData v₀ P` under `(H1)` and `0 < P`. -/
theorem hasPeriodicWeakDeriv_periodicInitialData {v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) {P : ℝ} (hP : 0 < P) :
    HasPeriodicWeakDeriv P (periodicInitialData v₀ P) (periodicInitialDeriv v₀ dv₀ P) := by
  have h1top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
  have hu_cont := continuous_periodicInitialData hv hP
  have hdu_int : IntegrableOn (periodicInitialDeriv v₀ dv₀ P) (Ico (-P) P) volume := by
    have hcongr : EqOn (periodicInitialDeriv v₀ dv₀ P) (fun x ↦ dv₀ x - periodicSlopeLP v₀ P)
        (Ico (-P) P) := fun x hx ↦ periodicInitialDeriv_eq_on_Ico v₀ dv₀ hP hx
    exact (hv.dv_l1.integrableOn.sub (integrableOn_const (by simp [Real.volume_Ico]))).congr_fun
      (fun x hx ↦ (hcongr hx).symm) measurableSet_Ico
  refine (hasPeriodicWeakDeriv_iff _ _ _).2 ⟨periodicInitialData_per v₀ hP,
    periodicInitialDeriv_per v₀ dv₀ hP, hu_cont.integrableOn_Icc.mono_set Ico_subset_Icc_self,
    hdu_int, fun φ hφ_per hφ_sm ↦ ?_⟩
  set g : ℝ → ℝ := fun t ↦ dv₀ t - periodicSlopeLP v₀ P
  have hg_int : IntegrableOn g (Icc (-P) P) volume :=
    hv.dv_l1.integrableOn.sub (integrableOn_const (by simp [Real.volume_Icc]))
  have hu_rep : ∀ x ∈ Icc (-P) P,
      periodicInitialData v₀ P x = periodicInitialData v₀ P (-P) + ∫ t in (-P)..x, g t := by
    intro x hx
    rw [periodicInitialData_eq_on_Icc v₀ hP hx,
      periodicInitialData_eq_on_Ico v₀ hP ⟨le_rfl, by linarith⟩]
    have hdv_int := hv.sub_eq_intervalIntegral (-P) x
    have hc_int : ∫ _ in (-P)..x, periodicSlopeLP v₀ P = periodicSlopeLP v₀ P * (x - (-P)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hv.dv_l1.intervalIntegrable (a := -P) (b := x))
      intervalIntegrable_const, ← hdv_int, hc_int]
    ring
  have hcongr_lhs : ∫ x in (-P)..P, periodicInitialData v₀ P x * deriv φ x =
      periodicInitialData v₀ P (-P) * (∫ x in (-P)..P, deriv φ x) +
        ∫ x in (-P)..P, (∫ t in (-P)..x, g t) * deriv φ x := by
    have h1 : ∀ x ∈ uIcc (-P) P, periodicInitialData v₀ P x * deriv φ x =
        periodicInitialData v₀ P (-P) * deriv φ x + (∫ t in (-P)..x, g t) * deriv φ x := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      rw [hu_rep x hx]; ring
    rw [intervalIntegral.integral_congr h1]
    have hd_int : IntervalIntegrable (deriv φ) volume (-P) P :=
      (hφ_sm.continuous_deriv h1top).intervalIntegrable (-P) P
    have hp_cont : Continuous (fun x ↦ ∫ t in (-P)..x, g t) :=
      intervalIntegral.continuous_primitive (μ := volume)
        (fun a b ↦ (hv.dv_l1.intervalIntegrable (a := a) (b := b)).sub
          (intervalIntegrable_const (μ := volume)))
        (-P)
    have hp_int : IntervalIntegrable (fun x ↦ (∫ t in (-P)..x, g t) * deriv φ x) volume (-P) P :=
      (hp_cont.mul (hφ_sm.continuous_deriv h1top)).intervalIntegrable (-P) P
    rw [intervalIntegral.integral_add (hd_int.const_mul _) hp_int,
      intervalIntegral.integral_const_mul]
  have hd_zero : ∫ x in (-P)..P, deriv φ x = 0 := by
    have hφ1 : ContDiff ℝ 1 φ := hφ_sm.of_le h1top
    have hperP : φ P = φ (-P) := by have := hφ_per (-P); rwa [show -P + 2 * P = P by ring] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hφ1.differentiable one_ne_zero x).hasDerivAt)
      ((hφ1.continuous_deriv le_rfl).intervalIntegrable (-P) P), hperP, sub_self]
  have hg_zero : ∫ t in (-P)..P, g t = 0 := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hv.dv_l1.intervalIntegrable (a := -P) (b := P))
      intervalIntegrable_const, ← hv.sub_eq_intervalIntegral (-P) P,
      intervalIntegral.integral_const, smul_eq_mul, periodicSlopeLP_def]
    field_simp [hP.ne']
    ring
  have hibp := intervalIntegral_primitive_mul_deriv (a := -P) (b := P) (by linarith)
    hg_int (hφ_sm.of_le h1top)
  have hcongr_rhs : ∫ t in (-P)..P, g t * φ t =
      ∫ t in (-P)..P, periodicInitialDeriv v₀ dv₀ P t * φ t := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_set Ico_ae_eq_Ioc.symm,
      setIntegral_congr_set Ico_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
      rw [periodicInitialDeriv_eq_on_Ico v₀ dv₀ hP ht]
  rw [hcongr_lhs, hd_zero, mul_zero, zero_add, hibp, hg_zero, zero_mul, zero_sub, hcongr_rhs]

/-- **Lemma 2** (`\label{lem.init.perio.to.nonperiod}`): for any `v₀` satisfying `(H1)` and any
`P ≥ 1`, `periodicInitialData v₀ P` satisfies `(H4)` with `linftyNormPer`, `L¹`, total variation,
and `L log L` norms bounded uniformly in `P`. -/
theorem isPeriodicInitialDataH4_periodicInitialData {v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) {P : ℝ} (hP : 1 ≤ P) :
    IsPeriodicInitialDataH4 P (periodicSlopeLP v₀ P)
      (periodicInitialData v₀ P) (periodicInitialDeriv v₀ dv₀ P) ∧
    linftyNormPer P (periodicInitialData v₀ P) ≤ 2 * linftyNormReal v₀ ∧
    periodicTV P (periodicInitialData v₀ P) ≤ 4 * linftyNormReal v₀ := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hu_cont := continuous_periodicInitialData hv hP0
  have hmem_top : MemLp (periodicInitialData v₀ P) ⊤ (volume.restrict (Ico (-P) P)) :=
    memLp_top_of_bound hu_cont.aestronglyMeasurable (2 * linftyNormReal v₀)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact periodicInitialData_bound hv hP0 x)
  have h_h4 : IsPeriodicInitialDataH4 P (periodicSlopeLP v₀ P)
      (periodicInitialData v₀ P) (periodicInitialDeriv v₀ dv₀ P) :=
    { P_pos := hP0
      cont := hu_cont
      per := periodicInitialData_per v₀ hP0
      memLp_top := hmem_top
      weakDeriv := hasPeriodicWeakDeriv_periodicInitialData hv hP0
      du_l1 := ((hasPeriodicWeakDeriv_iff _ _ _).1
        (hasPeriodicWeakDeriv_periodicInitialData hv hP0)).2.2.2.1
      du_llogL := (periodicInitialData_llogL_bound hv hP).1
      ramp_mono := periodicInitialData_monotoneOn hv hP0 }
  have hlinf_le : linftyNormPer P (periodicInitialData v₀ P) ≤ 2 * linftyNormReal v₀ := by
    rw [linftyNormPer_def, eLpNorm_exponent_top hu_cont.aestronglyMeasurable]
    have helux : eLpNormEssSup (periodicInitialData v₀ P) (volume.restrict (Ico (-P) P)) ≤
        ENNReal.ofReal (2 * linftyNormReal v₀) :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact periodicInitialData_bound hv hP0 x)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top helux).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg zero_le_two (linftyNormReal_nonneg v₀)))
  exact ⟨h_h4, hlinf_le, h_h4.periodicTV_le.trans (periodicInitialData_l1_bound hv hP0)⟩

end Papers.arxiv_2501_18428
