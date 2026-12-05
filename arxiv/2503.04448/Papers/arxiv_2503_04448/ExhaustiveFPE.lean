module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.ExhaustivePicard
public import Papers.arxiv_2503_04448.ExhaustiveWaiting

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2503_04448.CircleCalculus
import Papers.arxiv_2503_04448.CircleTransforms
import Papers.arxiv_2503_04448.FPEBalance

/-!
# Analytical Components, Existence-Uniqueness, and Single-Arrival Solutions of the FPE

Analytical customer-spread components `fAlpha`, `fBR`, and full solution `fSolution`,
unconditional existence and uniqueness of the fixed-point integral equation in $C_\pi$
(`InCPi`), total-backlog and general Little's law consequences, and single-arrival closed-form
specializations (uniform and power-law arrival location densities) for Tim Engels, Ivo Adan,
Onno Boxma, and Jacques Resing, *Polling on a circle with non-uniform batch arrivals*
(`arXiv:2503.04448`), proved under standard Lean axioms.

## Source correspondence

* Section 4.2 (`main.tex`, `prop:FPE`, Remark, lines 341–362,
  539–609): existence, membership in $C_\pi$, uniqueness, and mean queue-length conservation.
* Section 4.3 (`main.tex`, `prop:partialsol`, Remark, Examples 1–2, lines 613–709): analytical
  splitting $f = f_\alpha + f_{B^R} + f_K$ and single-arrival closed forms.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section Helpers

private abbrev unitSq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma measurableSet_unitSq : MeasurableSet unitSq :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma measurable_indicator_unitSq {g : ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (heq : ∀ p ∈ unitSq, g p.1 p.2 = F p) :
    Measurable (unitSq.indicator (Function.uncurry g)) := by
  rw [Set.indicator_congr (f := Function.uncurry g) (g := F) fun p hp ↦ heq p hp]
  exact hF.indicator measurableSet_unitSq

private lemma abs_circleIntegral_le_circleIntegral_abs {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    |circleIntegral a b f| ≤ circleIntegral a b (fun u ↦ |f u|) := by
  have hstep {c d : ℝ} (hcd : c ≤ d) : |∫ x in c..d, f x| ≤ ∫ x in c..d, |f x| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hcd
  rw [circleIntegral_def, circleIntegral_def]; split_ifs with hab
  · exact hstep hab
  · exact (abs_add_le _ _).trans (add_le_add (hstep ha.2) (hstep hb.1))

end Helpers

namespace PollingCircle

section AnalyticalComponents

private lemma bddMeasIcc2_of_inCPi (pc : PollingCircle) {f : ℝ → ℝ → ℝ} (hf : InCPi pc f) :
    BddMeasIcc2 f := by
  obtain ⟨hm, hnn, C, hC0, hbd⟩ := (inCPi_iff pc f).mp hf; obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  refine (bddMeasIcc2_iff f).mpr ⟨hm, C * M, fun x hx y hy ↦ ?_⟩
  rw [abs_of_nonneg (hnn x hx y hy)]
  exact (hbd x hx y hy).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x hx)) hC0)

private lemma bddMeasIcc2_serverDensity_mul (pc : PollingCircle) {f : ℝ → ℝ → ℝ}
    (hf : BddMeasIcc2 f) : BddMeasIcc2 (fun x u ↦ pc.serverDensity u * f x u) := by
  obtain ⟨hm, C, hC⟩ := (bddMeasIcc2_iff f).mp hf; obtain ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
  let Ms : ℝ := pc.rho * M + (1 - pc.rho)
  have hMs0 : 0 ≤ Ms := add_nonneg (mul_nonneg pc.rho_pos.le hM0) pc.one_sub_rho_pos.le
  refine (bddMeasIcc2_iff _).mpr ⟨measurable_indicator_unitSq
      (F := fun p ↦ pc.serverDensity p.2 * unitSq.indicator (Function.uncurry f) p)
      ((pc.measurable_serverDensity.comp measurable_snd).mul hm)
      (fun p hp ↦ by rw [Set.indicator_of_mem hp]; rfl), Ms * max 0 C, fun x hx u hu ↦ ?_⟩
  have hsu : |pc.serverDensity u| ≤ Ms := by
    rw [abs_of_nonneg (pc.serverDensity_nonneg hu), pc.serverDensity_def]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM u hu)) pc.rho_pos.le) le_rfl
  rw [abs_mul]
  exact mul_le_mul hsu ((hC x hx u hu).trans (le_max_right 0 C)) (abs_nonneg _) hMs0

private lemma intervalIntegrable_fpeKernel_integrand (pc : PollingCircle) {f : ℝ → ℝ → ℝ}
    (hf : BddMeasIcc2 f) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun u ↦ pc.serverDensity u * (pc.pi y * f x u + pc.pi x * f y u)) volume 0 1 := by
  have hsf := pc.bddMeasIcc2_serverDensity_mul hf
  exact (((hsf.intervalIntegrable_right hx).const_mul (pc.pi y)).add
    ((hsf.intervalIntegrable_right hy).const_mul (pc.pi x))).congr fun _ _ ↦ by ring

private lemma bddMeasIcc2_pi_snd (pc : PollingCircle) : BddMeasIcc2 (fun _ y ↦ pc.pi y) := by
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  exact (bddMeasIcc2_iff _).mpr ⟨measurable_indicator_unitSq (F := fun p ↦ pc.pi p.2)
    (pc.hpi_meas.comp measurable_snd) (fun _ _ ↦ rfl), M, fun _ _ y hy ↦ hM y hy⟩

private lemma bddMeasIcc2_pi_mul_ci (pc : PollingCircle) :
    BddMeasIcc2 (fun x y ↦ pc.pi y * circleIntegral x y pc.pi) := by
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  refine (bddMeasIcc2_iff _).mpr ⟨measurable_indicator_unitSq
      (F := fun p ↦ pc.pi p.2 * unitSq.indicator (fun q ↦ circleIntegral q.1 q.2 pc.pi) p)
      ((pc.hpi_meas.comp measurable_snd).mul
        (measurable_indicator_circleIntegral pc.pi_intervalIntegrable))
      (fun p hp ↦ by rw [Set.indicator_of_mem hp]), M, fun x hx y hy ↦ ?_⟩
  have hci := (circleIntegral_le_integral_zero_one hx hy pc.pi_intervalIntegrable
    pc.hpi_nonneg).trans_eq pc.hpi_int
  rw [abs_of_nonneg (mul_nonneg (pc.hpi_nonneg y hy) (circleIntegral_nonneg hx hy pc.hpi_nonneg))]
  exact (mul_le_of_le_one_right (pc.hpi_nonneg y hy) hci).trans ((le_abs_self _).trans (hM y hy))

/-- Pointwise addition preserves membership in the function class `InCPi`. -/
theorem inCPi_add (pc : PollingCircle) {f₁ f₂ : ℝ → ℝ → ℝ}
    (h₁ : InCPi pc f₁) (h₂ : InCPi pc f₂) : InCPi pc (fun x y ↦ f₁ x y + f₂ x y) := by
  obtain ⟨hm₁, hnn₁, C₁, hC₁0, hbd₁⟩ := (inCPi_iff pc f₁).mp h₁
  obtain ⟨hm₂, hnn₂, C₂, hC₂0, hbd₂⟩ := (inCPi_iff pc f₂).mp h₂
  exact (inCPi_iff pc _).mpr ⟨measurable_indicator_unitSq
      (F := fun p ↦ unitSq.indicator (Function.uncurry f₁) p +
        unitSq.indicator (Function.uncurry f₂) p)
      (hm₁.add hm₂) (fun p hp ↦ by rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; rfl),
    fun x hx y hy ↦ add_nonneg (hnn₁ x hx y hy) (hnn₂ x hx y hy),
    C₁ + C₂, add_nonneg hC₁0 hC₂0, fun x hx y hy ↦ by linarith [hbd₁ x hx y hy, hbd₂ x hx y hy]⟩

/-- Additivity of `PollingCircle.fpeKernel` on `[0, 1]^2` for functions in `InCPi`. -/
theorem fpeKernel_add (pc : PollingCircle) {f₁ f₂ : ℝ → ℝ → ℝ} (hf₁ : InCPi pc f₁)
    (hf₂ : InCPi pc f₂) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.fpeKernel (fun u v ↦ f₁ u v + f₂ u v) x y =
      pc.fpeKernel f₁ x y + pc.fpeKernel f₂ x y := by
  have hi₁ := pc.intervalIntegrable_fpeKernel_integrand (pc.bddMeasIcc2_of_inCPi hf₁) hx hy
  have hi₂ := pc.intervalIntegrable_fpeKernel_integrand (pc.bddMeasIcc2_of_inCPi hf₂) hx hy
  rw [pc.fpeKernel_def, pc.fpeKernel_def, pc.fpeKernel_def, ← mul_add,
    ← circleIntegral_add hx hy hi₁ hi₂]
  exact congrArg (pc.rho * ·) (circleIntegral_congr_Icc hx hy fun _ _ ↦ by ring)

/-- Subtraction linearity of `PollingCircle.fpeKernel` on `[0, 1]^2` for functions in `InCPi`. -/
theorem fpeKernel_sub (pc : PollingCircle) {f₁ f₂ : ℝ → ℝ → ℝ} (hf₁ : InCPi pc f₁)
    (hf₂ : InCPi pc f₂) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.fpeKernel (fun u v ↦ f₁ u v - f₂ u v) x y =
      pc.fpeKernel f₁ x y - pc.fpeKernel f₂ x y := by
  have hi₁ := pc.intervalIntegrable_fpeKernel_integrand (pc.bddMeasIcc2_of_inCPi hf₁) hx hy
  have hi₂ := pc.intervalIntegrable_fpeKernel_integrand (pc.bddMeasIcc2_of_inCPi hf₂) hx hy
  rw [pc.fpeKernel_def, pc.fpeKernel_def, pc.fpeKernel_def, ← mul_sub,
    ← circleIntegral_sub hx hy hi₁ hi₂]
  exact congrArg (pc.rho * ·) (circleIntegral_congr_Icc hx hy fun _ _ ↦ by ring)

/-- Travel-time analytical component $f_\alpha(x, y)$ of the customer-spread density:
$\frac{\lambda \mathbb{E}[K] \pi(x) \alpha}{1 - \rho}
\int_x^{y*} [\rho \pi(u) + 1 - \rho]\,\mathrm{d}u$. -/
def fAlpha (pc : PollingCircle) (x y : ℝ) : ℝ :=
  (pc.lam * pc.meanBatch * pc.pi x * pc.α / (1 - pc.rho)) * circleIntegral x y pc.serverDensity

/-- Definitional formula for `PollingCircle.fAlpha`. -/
theorem fAlpha_def (pc : PollingCircle) (x y : ℝ) :
    pc.fAlpha x y = (pc.lam * pc.meanBatch * pc.pi x * pc.α / (1 - pc.rho)) *
      circleIntegral x y pc.serverDensity := (rfl)

/-- Residual-service analytical component $f_{B^R}(x, y)$ of the customer-spread density. -/
def fBR (pc : PollingCircle) (x y : ℝ) : ℝ :=
  (pc.rho * pc.pi y / pc.serverDensity y) *
      (pc.lam * pc.meanBatch * pc.pi x * pc.secondService / (2 * pc.meanService)) +
    (pc.rho * pc.pi y / pc.serverDensity y) *
      (pc.lam * pc.meanBatch * pc.pi x * pc.rho * pc.secondService /
        ((1 - pc.rho) * pc.meanService)) * circleIntegral x y pc.pi

/-- Definitional formula for `PollingCircle.fBR`. -/
theorem fBR_def (pc : PollingCircle) (x y : ℝ) :
    pc.fBR x y = (pc.rho * pc.pi y / pc.serverDensity y) *
        (pc.lam * pc.meanBatch * pc.pi x * pc.secondService / (2 * pc.meanService)) +
      (pc.rho * pc.pi y / pc.serverDensity y) *
        (pc.lam * pc.meanBatch * pc.pi x * pc.rho * pc.secondService /
          ((1 - pc.rho) * pc.meanService)) * circleIntegral x y pc.pi := (rfl)

/-- Combined canonical customer-spread density $f(x, y) = f_\alpha(x, y) + f_{B^R}(x, y) +
f_K(x, y)$. -/
def fSolution (pc : PollingCircle) (x y : ℝ) : ℝ :=
  pc.fAlpha x y + pc.fBR x y + pc.fKSolution x y

/-- Definitional formula for `PollingCircle.fSolution`. -/
theorem fSolution_def (pc : PollingCircle) (x y : ℝ) :
    pc.fSolution x y = pc.fAlpha x y + pc.fBR x y + pc.fKSolution x y := (rfl)

/-- The travel-time component `PollingCircle.fAlpha` belongs to `InCPi pc`. -/
theorem inCPi_fAlpha (pc : PollingCircle) : InCPi pc pc.fAlpha := by
  have hm_ci := measurable_indicator_circleIntegral pc.serverDensity_intervalIntegrable
  refine (inCPi_iff pc pc.fAlpha).mpr ⟨measurable_indicator_unitSq
      (F := fun p ↦ (pc.lam * pc.meanBatch * pc.pi p.1 * pc.α / (1 - pc.rho)) *
        unitSq.indicator (fun q ↦ circleIntegral q.1 q.2 pc.serverDensity) p)
      ((((measurable_const.mul (pc.hpi_meas.comp measurable_fst)).mul measurable_const).div
        measurable_const).mul hm_ci) (fun p hp ↦ by rw [fAlpha_def, Set.indicator_of_mem hp]),
    fun x hx y hy ↦ by
      rw [fAlpha_def]
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pc.hlam.le
        pc.meanBatch_pos.le) (pc.hpi_nonneg x hx)) pc.hα.le) pc.one_sub_rho_pos.le)
        (circleIntegral_nonneg hx hy fun _ hu ↦ pc.serverDensity_nonneg hu),
    pc.lam * pc.meanBatch * pc.α / (1 - pc.rho),
    div_nonneg (mul_nonneg (mul_nonneg pc.hlam.le pc.meanBatch_pos.le) pc.hα.le)
      pc.one_sub_rho_pos.le, fun x hx y hy ↦ ?_⟩
  have hci := (circleIntegral_le_integral_zero_one hx hy pc.serverDensity_intervalIntegrable
    fun _ hu ↦ pc.serverDensity_nonneg hu).trans_eq pc.integral_serverDensity
  rw [fAlpha_def]
  exact (mul_le_mul_of_nonneg_left hci (div_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg pc.hlam.le pc.meanBatch_pos.le) (pc.hpi_nonneg x hx)) pc.hα.le)
    pc.one_sub_rho_pos.le)).trans_eq (by ring)

private def gBR (pc : PollingCircle) (x y : ℝ) : ℝ :=
  pc.rho * pc.pi y * (pc.lam * pc.meanBatch * pc.secondService / (2 * pc.meanService)) +
    pc.rho * pc.pi y * (pc.lam * pc.meanBatch * pc.rho * pc.secondService /
      ((1 - pc.rho) * pc.meanService)) * circleIntegral x y pc.pi

private lemma fBR_eq_fOfG_gBR (pc : PollingCircle) : pc.fBR = pc.fOfG pc.gBR := by
  ext x y; rw [fBR_def, fOfG_def]; dsimp only [gBR]; ring

private lemma gBR_nonneg (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ pc.gBR x y := by
  dsimp only [gBR]
  have := pc.hlam.le; have := pc.meanBatch_pos.le; have := pc.meanService_pos.le
  have := pc.secondService_nonneg; have := pc.rho_pos.le; have := pc.one_sub_rho_pos.le
  have := pc.hpi_nonneg y hy; have := circleIntegral_nonneg hx hy pc.hpi_nonneg
  positivity

private lemma bddMeasIcc2_gBR (pc : PollingCircle) : BddMeasIcc2 pc.gBR := by
  have heq : pc.gBR = fun x y ↦
      (pc.rho * (pc.lam * pc.meanBatch * pc.secondService / (2 * pc.meanService))) * pc.pi y +
      (pc.rho * (pc.lam * pc.meanBatch * pc.rho * pc.secondService /
        ((1 - pc.rho) * pc.meanService))) * (pc.pi y * circleIntegral x y pc.pi) := by
    ext x y; dsimp only [gBR]; ring
  rw [heq]; exact (pc.bddMeasIcc2_pi_snd.const_mul _).add (pc.bddMeasIcc2_pi_mul_ci.const_mul _)

/-- The residual-service component `PollingCircle.fBR` belongs to `InCPi pc`. -/
theorem inCPi_fBR (pc : PollingCircle) : InCPi pc pc.fBR := by
  rw [pc.fBR_eq_fOfG_gBR]
  exact pc.inCPi_fOfG pc.bddMeasIcc2_gBR fun _ hx _ hy ↦ pc.gBR_nonneg hx hy

/-- The combined customer-spread density `PollingCircle.fSolution` belongs to `InCPi pc`. -/
theorem inCPi_fSolution (pc : PollingCircle) : InCPi pc pc.fSolution :=
  pc.inCPi_add (pc.inCPi_add pc.inCPi_fAlpha pc.inCPi_fBR) pc.inCPi_fKSolution

/-- `PollingCircle.fAlpha` solves the fixed-point component equation driven by the travel-time
inhomogeneous term on `[0, 1]^2`. -/
theorem serverDensity_mul_fAlpha (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.serverDensity y * pc.fAlpha x y = pc.fpeKernel pc.fAlpha x y +
      pc.lam * pc.meanBatch * pc.pi x * pc.α * circleIntegral x y pc.serverDensity := by
  let c₀ : ℝ := pc.lam * pc.meanBatch * pc.α / (1 - pc.rho)
  have hkern : pc.fpeKernel pc.fAlpha x y =
      pc.rho * (c₀ * pc.pi x * pc.pi y) * circleIntegral x y pc.serverDensity := by
    rw [pc.fpeKernel_def, circleIntegral_congr_Icc hx hy (fun u _ ↦ by
        rw [fAlpha_def, fAlpha_def]; dsimp only [c₀]; ring : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        pc.serverDensity u * (pc.pi y * pc.fAlpha x u + pc.pi x * pc.fAlpha y u) =
          (c₀ * pc.pi x * pc.pi y) * (pc.serverDensity u *
            (circleIntegral x u pc.serverDensity + circleIntegral y u pc.serverDensity))),
      circleIntegral_smul, circleIntegral_symm_fubini hx hy pc.serverDensity_intervalIntegrable,
      pc.integral_serverDensity, one_mul, ← mul_assoc]
  rw [hkern, fAlpha_def, pc.serverDensity_def]; dsimp only [c₀]
  field_simp [pc.one_sub_rho_pos.ne']

/-- `PollingCircle.fBR` solves the fixed-point component equation driven by the residual-service
inhomogeneous term on `[0, 1]^2`. -/
theorem serverDensity_mul_fBR (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.serverDensity y * pc.fBR x y = pc.fpeKernel pc.fBR x y +
      pc.lam * pc.meanBatch * pc.pi x *
        (pc.rho * pc.secondService / (2 * pc.meanService)) * pc.pi y := by
  let c₁ : ℝ := pc.lam * pc.meanBatch * pc.secondService / (2 * pc.meanService)
  let c₂ : ℝ := pc.lam * pc.meanBatch * pc.rho * pc.secondService / ((1 - pc.rho) * pc.meanService)
  have hg_kern : pc.picardKernel pc.gBR x y =
      pc.rho * pc.pi y * c₂ * circleIntegral x y pc.pi := by
    have hi_pair : IntervalIntegrable
        (fun u ↦ pc.pi u * (circleIntegral x u pc.pi + circleIntegral y u pc.pi)) volume 0 1 :=
      ((intervalIntegrable_mul_circleIntegral hx pc.pi_intervalIntegrable
        pc.pi_intervalIntegrable).add
        (intervalIntegrable_mul_circleIntegral hy pc.pi_intervalIntegrable
          pc.pi_intervalIntegrable)).congr fun _ _ ↦ by ring
    rw [pc.picardKernel_def, circleIntegral_congr_Icc hx hy (fun u _ ↦ by
        dsimp only [gBR, c₁, c₂]; ring : ∀ u ∈ Set.Icc (0 : ℝ) 1, pc.gBR x u + pc.gBR y u =
          (2 * pc.rho * c₁) * pc.pi u +
            (pc.rho * c₂) * (pc.pi u * (circleIntegral x u pc.pi + circleIntegral y u pc.pi))),
      circleIntegral_add hx hy (pc.pi_intervalIntegrable.const_mul _) (hi_pair.const_mul _),
      circleIntegral_smul, circleIntegral_smul,
      circleIntegral_symm_fubini hx hy pc.pi_intervalIntegrable, pc.hpi_int, one_mul]
    dsimp only [c₁, c₂]; field_simp [pc.one_sub_rho_pos.ne', pc.meanService_pos.ne']; ring
  rw [pc.fBR_eq_fOfG_gBR, pc.serverDensity_mul_fOfG _ x hy, pc.fpeKernel_fOfG _ hx hy, hg_kern]
  dsimp only [gBR, c₁, c₂]; ring

/-- The combined analytical and Picard solution `PollingCircle.fSolution` solves the full
customer-spread fixed-point integral equation `IsFPESolution`. -/
theorem isFPESolution_fSolution (pc : PollingCircle) : IsFPESolution pc pc.fSolution := by
  rw [isFPESolution_iff]; intro x hx y hy
  have hk_add : pc.fpeKernel pc.fSolution x y =
      pc.fpeKernel pc.fAlpha x y + pc.fpeKernel pc.fBR x y + pc.fpeKernel pc.fKSolution x y := by
    change pc.fpeKernel (fun u v ↦ (pc.fAlpha u v + pc.fBR u v) + pc.fKSolution u v) x y = _
    rw [pc.fpeKernel_add (pc.inCPi_add pc.inCPi_fAlpha pc.inCPi_fBR) pc.inCPi_fKSolution hx hy,
      pc.fpeKernel_add pc.inCPi_fAlpha pc.inCPi_fBR hx hy]
  have hbK_inh : pc.pi x * pc.bK x y = pc.lam * pc.meanBatch * pc.pi x *
      (pc.meanService * pc.pi y * (pc.secondFactBatch / pc.meanBatch) *
        circleIntegral x y pc.serverDensity) := by
    rw [pc.bK_def, show pc.rho * pc.secondFactBatch =
      pc.lam * pc.meanBatch * pc.meanService * pc.secondFactBatch by rw [pc.rho_def]]; ring
  calc pc.serverDensity y * pc.fSolution x y
      = pc.serverDensity y * pc.fAlpha x y + pc.serverDensity y * pc.fBR x y +
          pc.serverDensity y * pc.fKSolution x y := by rw [fSolution_def]; ring
    _ = pc.fpeKernel pc.fSolution x y + pc.fpeInhomog x y := by
        rw [pc.serverDensity_mul_fAlpha hx hy, pc.serverDensity_mul_fBR hx hy,
          pc.serverDensity_mul_fKSolution hx hy, hk_add, hbK_inh, pc.fpeInhomog_def]; ring

end AnalyticalComponents

section ExistenceAndUniqueness

private lemma picardKernel_nonneg (pc : PollingCircle) {g : ℝ → ℝ → ℝ}
    (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u v)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pc.picardKernel g x y := by
  rw [pc.picardKernel_def]
  exact mul_nonneg (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy))
    (circleIntegral_nonneg hx hy fun u hu ↦ add_nonneg (hg x hx u hu) (hg y hy u hu))

private lemma picardKernel_mono (pc : PollingCircle) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : BddMeasIcc2 g₁) (hg₂ : BddMeasIcc2 g₂)
    (hle : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, g₁ u v ≤ g₂ u v)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.picardKernel g₁ x y ≤ pc.picardKernel g₂ x y := by
  rw [pc.picardKernel_def, pc.picardKernel_def]
  exact mul_le_mul_of_nonneg_left (circleIntegral_mono hx hy
      ((hg₁.intervalIntegrable_right hx).add (hg₁.intervalIntegrable_right hy))
      ((hg₂.intervalIntegrable_right hx).add (hg₂.intervalIntegrable_right hy))
      fun u hu ↦ add_le_add (hle x hx u hu) (hle y hy u hu))
    (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy))

private lemma abs_picardKernel_le_picardKernel_abs (pc : PollingCircle) {h : ℝ → ℝ → ℝ}
    (hh : BddMeasIcc2 h) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.picardKernel h x y| ≤ pc.picardKernel (fun u v ↦ |h u v|) x y := by
  rw [pc.picardKernel_def, pc.picardKernel_def, abs_mul, abs_mul,
    abs_of_pos pc.rho_pos, abs_of_nonneg (pc.hpi_nonneg y hy)]
  exact mul_le_mul_of_nonneg_left ((abs_circleIntegral_le_circleIntegral_abs hx hy _).trans
      (circleIntegral_mono hx hy
        (((hh.intervalIntegrable_right hx).add (hh.intervalIntegrable_right hy)).norm)
        ((hh.abs.intervalIntegrable_right hx).add (hh.abs.intervalIntegrable_right hy))
        fun u _ ↦ abs_add_le (h x u) (h y u)))
    (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy))

/-- Unconditional uniqueness on `[0, 1]^2` of solutions to `IsFPESolution` in `InCPi`, holding
without positivity assumptions on the arrival density `pi`. -/
theorem isFPESolution_unique_inCPi (pc : PollingCircle) {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : InCPi pc f₁) (hf₂ : InCPi pc f₂) (hs₁ : IsFPESolution pc f₁)
    (hs₂ : IsFPESolution pc f₂) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : f₁ x y = f₂ x y := by
  classical
  obtain ⟨hm₁, hnn₁, C₁, hC₁0, hbd₁⟩ := (inCPi_iff pc f₁).mp hf₁
  obtain ⟨hm₂, hnn₂, C₂, hC₂0, hbd₂⟩ := (inCPi_iff pc f₂).mp hf₂
  have hdiff_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |f₁ u v - f₂ u v| ≤ (C₁ + C₂) * pc.pi u := fun u hu v hv ↦ abs_le.mpr
    ⟨by nlinarith [pc.hpi_nonneg u hu, hnn₁ u hu v hv, hbd₂ u hu v hv],
     by nlinarith [pc.hpi_nonneg u hu, hnn₂ u hu v hv, hbd₁ u hu v hv]⟩
  let h : ℝ → ℝ → ℝ := fun u v ↦
    if pc.pi u = 0 then 0 else pc.serverDensity v * (f₁ u v - f₂ u v) / pc.pi u
  have hh_bm : BddMeasIcc2 h := by
    obtain ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
    let Ms : ℝ := pc.rho * M + (1 - pc.rho)
    have hMs0 : 0 ≤ Ms := add_nonneg (mul_nonneg pc.rho_pos.le hM0) pc.one_sub_rho_pos.le
    refine (bddMeasIcc2_iff h).mpr ⟨measurable_indicator_unitSq
        (F := fun p ↦ if pc.pi p.1 = 0 then 0 else pc.serverDensity p.2 *
          (unitSq.indicator (Function.uncurry f₁) p -
            unitSq.indicator (Function.uncurry f₂) p) / pc.pi p.1)
        (measurable_const.ite (measurableSet_eq_fun (pc.hpi_meas.comp measurable_fst)
          measurable_const) (((pc.measurable_serverDensity.comp measurable_snd).mul
            (hm₁.sub hm₂)).div (pc.hpi_meas.comp measurable_fst)))
        (fun p hp ↦ by dsimp only [h]; rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; rfl),
      Ms * (C₁ + C₂), fun u hu v hv ↦ ?_⟩
    dsimp only [h]; split_ifs with hpi0
    · rw [abs_zero]; exact mul_nonneg hMs0 (add_nonneg hC₁0 hC₂0)
    · have hpi_pos : 0 < pc.pi u := lt_of_le_of_ne (pc.hpi_nonneg u hu) (Ne.symm hpi0)
      have hsv : pc.serverDensity v ≤ Ms := by
        rw [pc.serverDensity_def]; exact add_le_add
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM v hv)) pc.rho_pos.le) le_rfl
      rw [abs_div, abs_mul, abs_of_pos (pc.serverDensity_pos hv), abs_of_pos hpi_pos,
        div_le_iff₀ hpi_pos]
      exact (mul_le_mul hsv (hdiff_bd u hu v hv) (abs_nonneg _) hMs0).trans_eq (by ring)
  have hpi_mul_h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      pc.pi u * h u v = pc.serverDensity v * (f₁ u v - f₂ u v) := fun u hu v hv ↦ by
    dsimp only [h]; split_ifs with hpi0
    · have hdf0 : f₁ u v - f₂ u v = 0 :=
        abs_nonpos_iff.mp (by have hb := hdiff_bd u hu v hv; rwa [hpi0, mul_zero] at hb)
      rw [hpi0, zero_mul, hdf0, mul_zero]
    · exact mul_div_cancel₀ _ hpi0
  have hpi_eq_kern : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      pc.pi u * h u v = pc.pi u * pc.picardKernel h u v := fun u hu v hv ↦ by
    rw [hpi_mul_h u hu v hv, show pc.serverDensity v * (f₁ u v - f₂ u v) =
        pc.fpeKernel (fun a b ↦ f₁ a b - f₂ a b) u v by
      rw [pc.fpeKernel_sub hf₁ hf₂ hu hv]
      linarith [(isFPESolution_iff pc f₁).mp hs₁ u hu v hv,
        (isFPESolution_iff pc f₂).mp hs₂ u hu v hv],
      pc.fpeKernel_def, pc.picardKernel_def, circleIntegral_congr_Icc hu hv (fun w hw ↦ by
        calc pc.serverDensity w * (pc.pi v * (f₁ u w - f₂ u w) + pc.pi u * (f₁ v w - f₂ v w))
            = pc.pi v * (pc.serverDensity w * (f₁ u w - f₂ u w)) +
                pc.pi u * (pc.serverDensity w * (f₁ v w - f₂ v w)) := by ring
          _ = (pc.pi u * pc.pi v) * (h u w + h v w) := by
              rw [← hpi_mul_h u hu w hw, ← hpi_mul_h v hv w hw]; ring),
      circleIntegral_smul]; ring
  let habs : ℝ → ℝ → ℝ := fun u v ↦ |h u v|
  have hhabs_bm : BddMeasIcc2 habs := hh_bm.abs
  have hstep1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      habs u v ≤ pc.picardKernel habs u v := fun u hu v hv ↦ by
    by_cases hpi0 : pc.pi u = 0
    · rw [show habs u v = 0 by simp [habs, h, hpi0]]
      exact pc.picardKernel_nonneg (fun _ _ _ _ ↦ abs_nonneg _) hu hv
    · dsimp only [habs]; rw [mul_left_cancel₀ hpi0 (hpi_eq_kern u hu v hv)]
      exact pc.abs_picardKernel_le_picardKernel_abs hh_bm hu hv
  have hiter_le : ∀ (n : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      habs u v ≤ ((pc.picardKernel^[n + 1]) habs) u v := by
    intro n; induction n with
    | zero => intro u hu v hv; simpa only [zero_add, Function.iterate_one] using hstep1 u hu v hv
    | succ n ih =>
      intro u hu v hv; rw [Function.iterate_succ_apply']
      exact (hstep1 u hu v hv).trans (pc.picardKernel_mono hhabs_bm
        (pc.bddMeasIcc2_iterate_picardKernel hhabs_bm (n + 1)) ih hu hv)
  have htend : Tendsto (fun n : ℕ ↦ (4 * pc.pi y * supNormIcc2 habs * pc.rho) * pc.rho ^ n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one pc.rho_pos.le pc.rho_lt_one).const_mul _
  have hhxy0 : h x y = 0 := abs_nonpos_iff.mp <| ge_of_tendsto' htend fun n ↦
    (hiter_le n x hx y hy).trans <| (le_abs_self _).trans <|
      (pc.abs_iterate_picardKernel_succ_le hhabs_bm n hx hy).trans_eq (by rw [pow_succ]; ring)
  have hs_diff : pc.serverDensity y * (f₁ x y - f₂ x y) = 0 := by
    rw [← hpi_mul_h x hx y hy, hhxy0, mul_zero]
  linarith [(mul_eq_zero.mp hs_diff).resolve_left (pc.serverDensity_pos hy).ne']

/-- Any function $f \in C_\pi$ solving `IsFPESolution` decomposes on `[0, 1]^2` as
$f(x, y) = f_\alpha(x, y) + f_{B^R}(x, y) + f_K(x, y)$. -/
theorem eq_fSolution_of_inCPi_isFPESolution (pc : PollingCircle) {f : ℝ → ℝ → ℝ}
    (hf : InCPi pc f) (hs : IsFPESolution pc f)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f x y = pc.fAlpha x y + pc.fBR x y + pc.fKSolution x y := by
  rw [← pc.fSolution_def]
  exact pc.isFPESolution_unique_inCPi hf pc.inCPi_fSolution hs pc.isFPESolution_fSolution hx hy

/-- Unconditional existence and uniqueness of the solution to the customer-spread fixed-point
equation in `InCPi`: `PollingCircle.fSolution` belongs to `InCPi` and solves `IsFPESolution`,
and every function satisfying both agrees with `fSolution` on `[0, 1]^2`. -/
theorem existsUnique_inCPi_isFPESolution (pc : PollingCircle) :
    (InCPi pc pc.fSolution ∧ IsFPESolution pc pc.fSolution) ∧
      ∀ f : ℝ → ℝ → ℝ, InCPi pc f → IsFPESolution pc f →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f x y = pc.fSolution x y :=
  ⟨⟨pc.inCPi_fSolution, pc.isFPESolution_fSolution⟩, fun _ hf hs _ hx _ hy ↦
    pc.isFPESolution_unique_inCPi hf pc.inCPi_fSolution hs pc.isFPESolution_fSolution hx hy⟩

/-- Every solution $f \in C_\pi$ of `IsFPESolution` integrates against `serverDensity` to the
stationary mean queue length `expectedQueueLength`. -/
theorem integral_serverDensity_mul_eq_expectedQueueLength (pc : PollingCircle)
    {f : ℝ → ℝ → ℝ} (hf : InCPi pc f) (hs : IsFPESolution pc f) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pc.serverDensity y * f x y) =
      pc.expectedQueueLength := by
  rw [integral_serverDensity_mul_eq_of_isFPESolution pc hf hs, pc.expectedQueueLength_def]; ring

/-- Integrating `serverDensity y * fSolution x y` over `[0, 1]^2` yields the stationary mean
number of waiting customers `expectedQueueLength`. -/
theorem integral_serverDensity_mul_fSolution_eq_expectedQueueLength (pc : PollingCircle) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pc.serverDensity y * pc.fSolution x y) =
      pc.expectedQueueLength :=
  pc.integral_serverDensity_mul_eq_expectedQueueLength pc.inCPi_fSolution pc.isFPESolution_fSolution

/-- The canonical customer-spread solution `PollingCircle.fSolution` satisfies the general
Little's law identity `SatisfiesLittleLawGeneral` with conditional waiting time `condWait`. -/
theorem satisfiesLittleLawGeneral_fSolution (pc : PollingCircle) :
    SatisfiesLittleLawGeneral pc pc.fSolution (pc.condWait pc.fSolution) :=
  satisfiesLittleLawGeneral_of_isFPESolution pc pc.inCPi_fSolution pc.isFPESolution_fSolution

/-- Spatial invariance of the mean number of waiting customers under exhaustive polling:
`PollingCircle.expectedQueueLength` depends only on `α`, `lam`, `batchLaw`, and `serviceLaw`,
and is independent of the arrival location density `pi`. -/
theorem expectedQueueLength_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hservice : pc₁.serviceLaw = pc₂.serviceLaw) :
    pc₁.expectedQueueLength = pc₂.expectedQueueLength := by
  have hK : pc₁.meanBatch = pc₂.meanBatch := by
    rw [meanBatch_def, meanBatch_def, hbatch]
  have hK2 : pc₁.secondFactBatch = pc₂.secondFactBatch := by
    rw [secondFactBatch_def, secondFactBatch_def, hbatch]
  have hB : pc₁.meanService = pc₂.meanService := by
    rw [meanService_def, meanService_def, hservice]
  have hB2 : pc₁.secondService = pc₂.secondService := by
    rw [secondService_def, secondService_def, hservice]
  have hρ : pc₁.rho = pc₂.rho := by
    rw [rho_def, rho_def, hlam, hK, hB]
  rw [expectedQueueLength_def, expectedQueueLength_def, hα, hlam, hK, hK2, hB, hB2, hρ]

/-- Spatial invariance of the server-weighted integral of `PollingCircle.fSolution` across any two
models sharing `α`, `lam`, `batchLaw`, and `serviceLaw`, regardless of `pi`. -/
theorem integral_serverDensity_mul_fSolution_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hservice : pc₁.serviceLaw = pc₂.serviceLaw) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pc₁.serverDensity y * pc₁.fSolution x y) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pc₂.serverDensity y * pc₂.fSolution x y) := by
  rw [pc₁.integral_serverDensity_mul_fSolution_eq_expectedQueueLength,
    pc₂.integral_serverDensity_mul_fSolution_eq_expectedQueueLength]
  exact expectedQueueLength_congr_of_params hα hlam hbatch hservice

end ExistenceAndUniqueness

section SingleArrivalSpecializations

/-- When $\mathbb{E}[K(K-1)] = 0$, the batch-excess inhomogeneous term `bK` vanishes. -/
theorem bK_eq_zero_of_secondFactBatch_eq_zero (pc : PollingCircle)
    (h : pc.secondFactBatch = 0) (x y : ℝ) : pc.bK x y = 0 := by rw [pc.bK_def, h]; ring

/-- When $\mathbb{E}[K(K-1)] = 0$, the auxiliary fixed point `gKSolution` vanishes. -/
theorem gKSolution_eq_zero_of_secondFactBatch_eq_zero (pc : PollingCircle)
    (h : pc.secondFactBatch = 0) (x y : ℝ) : pc.gKSolution x y = 0 := by
  have hb0 : pc.bK = fun _ _ ↦ 0 :=
    funext fun u ↦ funext fun v ↦ pc.bK_eq_zero_of_secondFactBatch_eq_zero h u v
  have hiter0 : ∀ k : ℕ, pc.picardIter (fun _ _ ↦ 0) (fun _ _ ↦ 0) k = fun _ _ ↦ 0 := by
    intro k; induction k with
    | zero => exact pc.picardIter_zero _ _
    | succ k ih =>
      ext u v; rw [picardIter_succ, ih, picardStep_def, picardKernel_def, circleIntegral_def]
      split_ifs <;> simp
  rw [pc.gKSolution_def, hb0, pc.picardLimit_def]; simp [hiter0]

/-- When $\mathbb{E}[K(K-1)] = 0$, the batch-excess component `fKSolution` vanishes. -/
theorem fKSolution_eq_zero_of_secondFactBatch_eq_zero (pc : PollingCircle)
    (h : pc.secondFactBatch = 0) (x y : ℝ) : pc.fKSolution x y = 0 := by
  rw [pc.fKSolution_def, pc.fOfG_def, pc.gKSolution_eq_zero_of_secondFactBatch_eq_zero h x y]; simp

/-- When $\mathbb{E}[K(K-1)] = 0$, `fSolution` reduces to the analytical sum `fAlpha + fBR`. -/
theorem fSolution_eq_fAlpha_add_fBR_of_secondFactBatch_eq_zero (pc : PollingCircle)
    (h : pc.secondFactBatch = 0) (x y : ℝ) : pc.fSolution x y = pc.fAlpha x y + pc.fBR x y := by
  rw [pc.fSolution_def, pc.fKSolution_eq_zero_of_secondFactBatch_eq_zero h x y, add_zero]

/-- Under deterministic single-customer arrivals (`batchLaw = Measure.dirac 1`), `meanBatch = 1`. -/
theorem meanBatch_eq_one_of_batchLaw_dirac_one (pc : PollingCircle)
    (hK : pc.batchLaw = Measure.dirac 1) : pc.meanBatch = 1 := by rw [pc.meanBatch_def, hK]; simp

/-- Under deterministic single-customer arrivals (`batchLaw = Measure.dirac 1`),
`secondFactBatch = 0`. -/
theorem secondFactBatch_eq_zero_of_batchLaw_dirac_one (pc : PollingCircle)
    (hK : pc.batchLaw = Measure.dirac 1) : pc.secondFactBatch = 0 := by
  rw [pc.secondFactBatch_def, hK]; simp

/-- Under single-customer arrivals (`batchLaw = Measure.dirac 1`), `fKSolution` vanishes. -/
theorem fKSolution_eq_zero_of_batchLaw_dirac_one (pc : PollingCircle)
    (hK : pc.batchLaw = Measure.dirac 1) (x y : ℝ) : pc.fKSolution x y = 0 :=
  pc.fKSolution_eq_zero_of_secondFactBatch_eq_zero
    (pc.secondFactBatch_eq_zero_of_batchLaw_dirac_one hK) x y

/-- Under single-customer arrivals (`batchLaw = Measure.dirac 1`), `fSolution = fAlpha + fBR`. -/
theorem fSolution_eq_fAlpha_add_fBR_of_batchLaw_dirac_one (pc : PollingCircle)
    (hK : pc.batchLaw = Measure.dirac 1) (x y : ℝ) :
    pc.fSolution x y = pc.fAlpha x y + pc.fBR x y :=
  pc.fSolution_eq_fAlpha_add_fBR_of_secondFactBatch_eq_zero
    (pc.secondFactBatch_eq_zero_of_batchLaw_dirac_one hK) x y

/-- Closed-form customer-spread density under single-customer arrivals (`K ≡ 1`) and uniform
arrival location density (`π ≡ 1` on `[0, 1]`), carrying the exact $\rho^2$ factor in the third
term. -/
theorem fSolution_eq_of_batchLaw_dirac_one_of_pi_eq_one (pc : PollingCircle)
    (hK : pc.batchLaw = Measure.dirac 1) (hpi : ∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.fSolution x y = pc.lam * pc.α / (1 - pc.rho) * circleDist x y +
      pc.rho * pc.lam * pc.secondService / (2 * pc.meanService) +
      pc.rho ^ 2 * pc.lam * pc.secondService / ((1 - pc.rho) * pc.meanService) *
        circleDist x y := by
  have hsd_one : ∀ u ∈ Set.Icc (0 : ℝ) 1, pc.serverDensity u = 1 := fun u hu ↦ by
    rw [pc.serverDensity_def, hpi u hu]; ring
  rw [pc.fSolution_eq_fAlpha_add_fBR_of_batchLaw_dirac_one hK x y, pc.fAlpha_def, pc.fBR_def,
    pc.meanBatch_eq_one_of_batchLaw_dirac_one hK, hpi x hx, hpi y hy, hsd_one y hy,
    circleIntegral_congr_Icc hx hy hsd_one, circleIntegral_congr_Icc hx hy hpi,
    circleIntegral_const_one]; ring

/-- Circular integral of the normalized power-law density $u \mapsto n u^{n-1}$ ($n \ge 1$). -/
theorem circleIntegral_power_eq {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    circleIntegral x y (fun u : ℝ ↦ (n : ℝ) * u ^ (n - 1)) =
      y ^ n - x ^ n + if y < x then 1 else 0 := by
  have hpow_int : ∀ a b : ℝ, ∫ u in a..b, (n : ℝ) * u ^ (n - 1) = b ^ n - a ^ n := fun a b ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp hn).ne'
    rw [Nat.sub_add_cancel hn, Nat.cast_sub hn]; simp only [Nat.cast_one, sub_add_cancel]
    field_simp [hn_ne]
  rw [circleIntegral_def]; by_cases hxy : x ≤ y
  · simp only [hxy, not_lt.mpr hxy, ↓reduceIte, hpow_int, add_zero]
  · simp only [hxy, lt_of_not_ge hxy, ↓reduceIte, hpow_int, one_pow, zero_pow (by omega : n ≠ 0)]
    ring

/-- Closed-form customer-spread density under single-customer arrivals (`K ≡ 1`) and power-law
arrival location density $\pi(u) = n u^{n-1}$ ($n \ge 1$) on `[0, 1]`, retaining the factor of
$\rho$ in the numerator of the third term. -/
theorem fSolution_eq_of_batchLaw_dirac_one_of_pi_eq_power (pc : PollingCircle)
    (hK : pc.batchLaw = Measure.dirac 1) {n : ℕ} (hn : 1 ≤ n)
    (hpi : ∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = (n : ℝ) * u ^ (n - 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.fSolution x y =
      (pc.lam * pc.α * (n : ℝ) * x ^ (n - 1) / (1 - pc.rho)) *
          ((1 - pc.rho) * circleDist x y + pc.rho * (y ^ n - x ^ n + if y < x then 1 else 0)) +
        (pc.rho * (n : ℝ) * y ^ (n - 1) / (pc.rho * (n : ℝ) * y ^ (n - 1) + 1 - pc.rho)) *
          ((n : ℝ) * x ^ (n - 1) * pc.lam * pc.secondService / (2 * pc.meanService)) +
        (pc.rho * (n : ℝ) * y ^ (n - 1) / (pc.rho * (n : ℝ) * y ^ (n - 1) + 1 - pc.rho)) *
          ((n : ℝ) * x ^ (n - 1) * pc.lam * pc.rho * pc.secondService /
            ((1 - pc.rho) * pc.meanService)) *
          (y ^ n - x ^ n + if y < x then 1 else 0) := by
  have hci_pi : circleIntegral x y pc.pi = y ^ n - x ^ n + if y < x then 1 else 0 := by
    rw [circleIntegral_congr_Icc hx hy hpi, circleIntegral_power_eq hn]
  have hci_sd : circleIntegral x y pc.serverDensity =
      (1 - pc.rho) * circleDist x y + pc.rho * (y ^ n - x ^ n + if y < x then 1 else 0) := by
    rw [show pc.serverDensity = fun u ↦ pc.rho * pc.pi u + (1 - pc.rho) * 1 by
        ext u; rw [pc.serverDensity_def]; ring,
      circleIntegral_add hx hy (pc.pi_intervalIntegrable.const_mul pc.rho)
        ((intervalIntegrable_const (c := (1 : ℝ))).const_mul (1 - pc.rho)),
      circleIntegral_smul, circleIntegral_smul, circleIntegral_const_one, hci_pi]; ring
  rw [pc.fSolution_eq_fAlpha_add_fBR_of_batchLaw_dirac_one hK x y, pc.fAlpha_def, pc.fBR_def,
    pc.meanBatch_eq_one_of_batchLaw_dirac_one hK, hpi x hx, hpi y hy, pc.serverDensity_def,
    hpi y hy, hci_sd, hci_pi]; ring

end SingleArrivalSpecializations

end PollingCircle

section PrintedFormulaCounterexamples

private lemma inCPi_congr_Icc (pc : PollingCircle) {f g : ℝ → ℝ → ℝ} (hf : InCPi pc f)
    (heq : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, g u v = f u v) : InCPi pc g := by
  obtain ⟨hm, hnn, C, hC0, hbd⟩ := (inCPi_iff pc f).mp hf
  exact (inCPi_iff pc g).mpr ⟨measurable_indicator_unitSq hm
      (fun p hp ↦ by rw [Set.indicator_of_mem hp]; exact heq p.1 hp.1 p.2 hp.2),
    fun u hu v hv ↦ (heq u hu v hv).symm ▸ hnn u hu v hv,
    C, hC0, fun u hu v hv ↦ (heq u hu v hv).symm ▸ hbd u hu v hv⟩

private lemma inCPi_fSolution_add_quarter_pi_ci (pc : PollingCircle) :
    InCPi pc (fun x y ↦ pc.fSolution x y +
      pc.fOfG (fun a b ↦ (1 / 4 : ℝ) * (pc.pi b * circleIntegral a b pc.pi)) x y) :=
  pc.inCPi_add pc.inCPi_fSolution
    (pc.inCPi_fOfG (pc.bddMeasIcc2_pi_mul_ci.const_mul (1 / 4)) fun _ hu _ hv ↦
      mul_nonneg (by norm_num)
        (mul_nonneg (pc.hpi_nonneg _ hv) (circleIntegral_nonneg hu hv pc.hpi_nonneg)))

/-- Representation of clockwise distance on `[0, 1]` as $y - x + \mathbf{1}_{\{y < x\}}$. -/
theorem circleDist_eq_sub_add_ite (x y : ℝ) :
    circleDist x y = y - x + if y < x then 1 else 0 := by
  rw [circleDist_def]; by_cases hxy : x ≤ y
  · simp only [hxy, not_lt.mpr hxy, ↓reduceIte, add_zero]
  · simp only [hxy, lt_of_not_ge hxy, ↓reduceIte]; ring

/-- Specializing the repaired power-law single-arrival formula at $n = 1$ recovers the repaired
uniform single-arrival formula identically. -/
theorem power_single_formula_one_eq_uniform_formula (α lam rho meanService secondService x y : ℝ) :
    (lam * α * ((1 : ℕ) : ℝ) * x ^ (1 - 1) / (1 - rho)) *
        ((1 - rho) * circleDist x y + rho * (y ^ 1 - x ^ 1 + if y < x then 1 else 0)) +
      (rho * ((1 : ℕ) : ℝ) * y ^ (1 - 1) / (rho * ((1 : ℕ) : ℝ) * y ^ (1 - 1) + 1 - rho)) *
        (((1 : ℕ) : ℝ) * x ^ (1 - 1) * lam * secondService / (2 * meanService)) +
      (rho * ((1 : ℕ) : ℝ) * y ^ (1 - 1) / (rho * ((1 : ℕ) : ℝ) * y ^ (1 - 1) + 1 - rho)) *
        (((1 : ℕ) : ℝ) * x ^ (1 - 1) * lam * rho * secondService / ((1 - rho) * meanService)) *
        (y ^ 1 - x ^ 1 + if y < x then 1 else 0) =
      lam * α / (1 - rho) * circleDist x y + rho * lam * secondService / (2 * meanService) +
        rho ^ 2 * lam * secondService / ((1 - rho) * meanService) * circleDist x y := by
  simp only [Nat.sub_self, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul,
    ← circleDist_eq_sub_add_ite x y]
  rw [show rho + 1 - rho = 1 by ring, div_one]; ring

/-- On any uniform single-arrival `PollingCircle` with $\alpha = 1$, $\lambda = 1/2$, $K \equiv 1$,
and $B \equiv 1$ ($\rho = 1/2$), the unique `InCPi` fixed-point solution evaluates at $(0, 1/2)$ to
$3/4$, whereas the formula omitting the second factor of $\rho$ in the third term evaluates to
$7/8$ and fails `IsFPESolution`. -/
theorem uniform_single_printed_formula_counterexample (pc : PollingCircle)
    (hα : pc.α = 1) (hlam : pc.lam = 1 / 2) (hK : pc.batchLaw = Measure.dirac 1)
    (hB : pc.serviceLaw = Measure.dirac (1 : ℝ≥0))
    (hpi : ∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = 1) :
    let fPrinted : ℝ → ℝ → ℝ := fun x y ↦
      pc.lam * pc.α / (1 - pc.rho) * circleDist x y +
        pc.rho * pc.lam * pc.secondService / (2 * pc.meanService) +
        pc.rho * pc.lam * pc.secondService / ((1 - pc.rho) * pc.meanService) * circleDist x y
    pc.fSolution 0 (1 / 2) = 3 / 4 ∧ fPrinted 0 (1 / 2) = 7 / 8 ∧
      pc.fSolution 0 (1 / 2) ≠ fPrinted 0 (1 / 2) ∧ ¬ IsFPESolution pc fPrinted := by
  intro fPrinted
  have hmB : pc.meanService = 1 := by rw [pc.meanService_def, hB]; simp
  have hsB : pc.secondService = 1 := by rw [pc.secondService_def, hB]; simp
  have hρ : pc.rho = 1 / 2 := by
    rw [pc.rho_def, hlam, pc.meanBatch_eq_one_of_batchLaw_dirac_one hK, hmB]; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdist : circleDist 0 (1 / 2) = 1 / 2 := by
    rw [circleDist_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hsol : pc.fSolution 0 (1 / 2) = 3 / 4 := by
    rw [pc.fSolution_eq_of_batchLaw_dirac_one_of_pi_eq_one hK hpi h0 hhalf,
      hα, hlam, hmB, hsB, hρ, hdist]; norm_num
  have hpr : fPrinted 0 (1 / 2) = 7 / 8 := by
    dsimp only [fPrinted]; rw [hα, hlam, hmB, hsB, hρ, hdist]; norm_num
  refine ⟨hsol, hpr, by rw [hsol, hpr]; norm_num, fun hpr_sol ↦ ?_⟩
  have hcpi_pr : InCPi pc fPrinted := inCPi_congr_Icc pc (inCPi_fSolution_add_quarter_pi_ci pc)
    fun u hu v hv ↦ by
      rw [pc.fSolution_eq_of_batchLaw_dirac_one_of_pi_eq_one hK hpi hu hv, pc.fOfG_def,
        pc.serverDensity_def, circleIntegral_congr_Icc hu hv hpi, circleIntegral_const_one,
        hpi u hu, hpi v hv]; dsimp only [fPrinted]; rw [hα, hlam, hmB, hsB, hρ]; ring
  have heq := pc.isFPESolution_unique_inCPi pc.inCPi_fSolution hcpi_pr
    pc.isFPESolution_fSolution hpr_sol h0 hhalf
  rw [hsol, hpr] at heq; norm_num at heq

/-- Non-vacuous `PollingCircle` counterexample witness realizing the discrepancy $3/4 \ne 7/8$
between the true fixed-point solution and the printed uniform single-arrival formula. -/
theorem exists_pollingCircle_uniform_single_counterexample :
    ∃ pc : PollingCircle,
      pc.α = 1 ∧ pc.lam = 1 / 2 ∧ pc.batchLaw = Measure.dirac 1 ∧
      pc.serviceLaw = Measure.dirac (1 : ℝ≥0) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = 1) ∧
      pc.fSolution 0 (1 / 2) = 3 / 4 ∧
      (pc.lam * pc.α / (1 - pc.rho) * circleDist 0 (1 / 2) +
        pc.rho * pc.lam * pc.secondService / (2 * pc.meanService) +
        pc.rho * pc.lam * pc.secondService / ((1 - pc.rho) * pc.meanService) *
          circleDist 0 (1 / 2)) = 7 / 8 := by
  let pc : PollingCircle :=
    { α := 1, lam := 1 / 2, batchLaw := Measure.dirac 1, serviceLaw := Measure.dirac (1 : ℝ≥0),
      pi := fun _ ↦ 1, hα := zero_lt_one, hlam := by norm_num, hbatch_prob := inferInstance,
      hbatch_pos := by simp, hbatch_sq := integrable_dirac eNorm_lt_top,
      hservice_prob := inferInstance, hservice_pos := by simp,
      hservice_sq := integrable_dirac eNorm_lt_top, hpi_meas := measurable_const,
      hpi_nonneg := fun _ _ ↦ zero_le_one, hpi_bdd := ⟨1, fun _ _ ↦ le_rfl⟩,
      hpi_int := by simp, hρ := by simp; norm_num }
  obtain ⟨hsol, hpr, _, _⟩ :=
    uniform_single_printed_formula_counterexample pc rfl rfl rfl rfl (fun _ _ ↦ rfl)
  exact ⟨pc, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, hsol, hpr⟩

/-- On any linear-density ($n = 2$, $\pi(u) = 2u$) single-arrival `PollingCircle` with $\alpha = 1$,
$\lambda = 1/2$, $K \equiv 1$, and $B \equiv 1$ ($\rho = 1/2$), the unique `InCPi` fixed-point
solution evaluates at $(1/4, 3/4)$ to $2/5$, whereas the formula omitting $\rho$ in the numerator
of the third term evaluates to $19/40$ and fails `IsFPESolution`. -/
theorem power_two_printed_formula_counterexample (pc : PollingCircle)
    (hα : pc.α = 1) (hlam : pc.lam = 1 / 2) (hK : pc.batchLaw = Measure.dirac 1)
    (hB : pc.serviceLaw = Measure.dirac (1 : ℝ≥0))
    (hpi : ∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = 2 * u) :
    let fPrinted : ℝ → ℝ → ℝ := fun x y ↦
      (pc.lam * pc.α * 2 * x / (1 - pc.rho)) *
          ((1 - pc.rho) * circleDist x y + pc.rho * (y ^ 2 - x ^ 2 + if y < x then 1 else 0)) +
        (pc.rho * 2 * y / (pc.rho * 2 * y + 1 - pc.rho)) *
          (2 * x * pc.lam * pc.secondService / (2 * pc.meanService)) +
        (pc.rho * 2 * y / (pc.rho * 2 * y + 1 - pc.rho)) *
          (2 * x * pc.lam * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
          (y ^ 2 - x ^ 2 + if y < x then 1 else 0)
    pc.fSolution (1 / 4) (3 / 4) = 2 / 5 ∧ fPrinted (1 / 4) (3 / 4) = 19 / 40 ∧
      pc.fSolution (1 / 4) (3 / 4) ≠ fPrinted (1 / 4) (3 / 4) ∧ ¬ IsFPESolution pc fPrinted := by
  intro fPrinted
  have hmB : pc.meanService = 1 := by rw [pc.meanService_def, hB]; simp
  have hsB : pc.secondService = 1 := by rw [pc.secondService_def, hB]; simp
  have hρ : pc.rho = 1 / 2 := by
    rw [pc.rho_def, hlam, pc.meanBatch_eq_one_of_batchLaw_dirac_one hK, hmB]; norm_num
  have hx : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdist : circleDist (1 / 4) (3 / 4) = 1 / 2 := by
    rw [circleDist_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]; norm_num
  have hpi2 : ∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = ((2 : ℕ) : ℝ) * u ^ (2 - 1) := fun u hu ↦ by
    simpa using hpi u hu
  have hsol : pc.fSolution (1 / 4) (3 / 4) = 2 / 5 := by
    rw [pc.fSolution_eq_of_batchLaw_dirac_one_of_pi_eq_power hK (n := 2) (by omega) hpi2 hx hy,
      hα, hlam, hmB, hsB, hρ, hdist]; norm_num
  have hpr : fPrinted (1 / 4) (3 / 4) = 19 / 40 := by
    dsimp only [fPrinted]; rw [hα, hlam, hmB, hsB, hρ, hdist]; norm_num
  refine ⟨hsol, hpr, by rw [hsol, hpr]; norm_num, fun hpr_sol ↦ ?_⟩
  have hcpi_pr : InCPi pc fPrinted := inCPi_congr_Icc pc (inCPi_fSolution_add_quarter_pi_ci pc)
    fun u hu v hv ↦ by
      rw [pc.fSolution_eq_of_batchLaw_dirac_one_of_pi_eq_power hK (n := 2) (by omega) hpi2 hu hv,
        pc.fOfG_def, pc.serverDensity_def, circleIntegral_congr_Icc hu hv hpi2,
        PollingCircle.circleIntegral_power_eq (n := 2) (by omega), hpi u hu, hpi v hv]
      dsimp only [fPrinted]; rw [hα, hlam, hmB, hsB, hρ]; ring
  have heq := pc.isFPESolution_unique_inCPi pc.inCPi_fSolution hcpi_pr
    pc.isFPESolution_fSolution hpr_sol hx hy
  rw [hsol, hpr] at heq; norm_num at heq

/-- Non-vacuous `PollingCircle` counterexample witness ($n = 2$, $\pi(u) = 2u$) realizing the
discrepancy $2/5 \ne 19/40$ between the true fixed-point solution and the printed power-law
single-arrival formula. -/
theorem exists_pollingCircle_power_two_counterexample :
    ∃ pc : PollingCircle,
      pc.α = 1 ∧ pc.lam = 1 / 2 ∧ pc.batchLaw = Measure.dirac 1 ∧
      pc.serviceLaw = Measure.dirac (1 : ℝ≥0) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = 2 * u) ∧
      pc.fSolution (1 / 4) (3 / 4) = 2 / 5 ∧
      ((pc.lam * pc.α * 2 * (1 / 4) / (1 - pc.rho)) *
          ((1 - pc.rho) * circleDist (1 / 4) (3 / 4) +
            pc.rho * ((3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 + if (3 / 4 : ℝ) < 1 / 4 then 1 else 0)) +
        (pc.rho * 2 * (3 / 4) / (pc.rho * 2 * (3 / 4) + 1 - pc.rho)) *
          (2 * (1 / 4) * pc.lam * pc.secondService / (2 * pc.meanService)) +
        (pc.rho * 2 * (3 / 4) / (pc.rho * 2 * (3 / 4) + 1 - pc.rho)) *
          (2 * (1 / 4) * pc.lam * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
          ((3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 + if (3 / 4 : ℝ) < 1 / 4 then 1 else 0)) =
        19 / 40 := by
  let pc : PollingCircle :=
    { α := 1, lam := 1 / 2, batchLaw := Measure.dirac 1, serviceLaw := Measure.dirac (1 : ℝ≥0),
      pi := fun u ↦ 2 * u, hα := zero_lt_one, hlam := by norm_num, hbatch_prob := inferInstance,
      hbatch_pos := by simp, hbatch_sq := integrable_dirac eNorm_lt_top,
      hservice_prob := inferInstance, hservice_pos := by simp,
      hservice_sq := integrable_dirac eNorm_lt_top, hpi_meas := measurable_const.mul measurable_id,
      hpi_nonneg := fun u hu ↦ by linarith [hu.1], hpi_bdd := ⟨2, fun u hu ↦ by linarith [hu.2]⟩,
      hpi_int := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num,
      hρ := by simp; norm_num }
  obtain ⟨hsol, hpr, _, _⟩ :=
    power_two_printed_formula_counterexample pc rfl rfl rfl rfl (fun _ _ ↦ rfl)
  exact ⟨pc, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, hsol, hpr⟩

end PrintedFormulaCounterexamples

end Papers.arxiv_2503_04448
