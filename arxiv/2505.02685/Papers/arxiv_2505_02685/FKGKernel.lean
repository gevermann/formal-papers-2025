module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric Integral Kernel and Cauchy-Schwarz Inequality for Approximate FKG

Push-forward tail probability measures on $[0, 1]$, reverse measures $\lambda^{\mathsf{R}}$,
the symmetrized kernel $K_c(\lambda, \nu)$, auxiliary functions $h$ and $q$, and the main
Cauchy-Schwarz inequality $K_c(\alpha, \beta)^2 \le K_0(\alpha, \alpha^{\mathsf{R}})\,
K_0(\beta, \beta^{\mathsf{R}})$ from Subsections 2.1–2.3 of `arXiv:2505.02685v2`.

## Main declarations

- `tailProb`, `tailPushforward`, `lintegral_map_volume_unitInterval`, `lintegral_tailPushforward`,
  `reverseUnitMeasure`, `reverseUnitMeasure_reverseUnitMeasure`, `fkgKernel`, `fkgKernel_zero_eq`,
  `fkgKernel_zero_reverseUnitMeasure_eq`.
- `fkgAuxH`, `fkgAuxH_eq_explicit`, `continuousOn_fkgAuxH`, `fkgAuxH_nonneg`,
  `integral_fkgAuxH_eq`, `setLIntegral_fkgAuxH_eq`.
- `fkgInvolution`, `fkgInvolution_mem_Icc`, `continuousOn_fkgInvolution`,
  `antitoneOn_fkgInvolution`, `fkgInvolution_involutive`, `div_sqrt_one_sub_mul_eq_fkgInvolution`,
  `one_sub_div_sqrt_eq_fkgInvolution`, `fkgInvolution_symm_identity`, `fkgKernel_sq_le`.

## Source correspondence

- Subsection 2.1 (`\label{def:push-forward}`, `\label{prop:change-of-variable}`,
  `\label{lem:FKG-main}`): `tailProb`, `tailPushforward`, `lintegral_map_volume_unitInterval`,
  `reverseUnitMeasure`, `fkgKernel`, `fkgKernel_sq_le`.
- Subsections 2.2–2.3 (`\label{prop:integration-h}`, `\label{prop:property-q}`,
  `\label{eq:property-q-1}`, `\label{eq:property-q-2}`): `fkgAuxH`, `integral_fkgAuxH_eq`,
  `fkgInvolution`, `fkgInvolution_symm_identity`, `fkgKernel_sq_le`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02685

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Push-forward measures, reverse measure, and symmetrized operator $K_c$ -/

section Pushforward

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The upper-tail probability function $a \mapsto P(X \ge a)$ valued in the unit interval
$[0, 1]$, defined for any function $X : \Omega \to \mathbb{R}$ on a probability space. -/
noncomputable def tailProb (X : Ω → ℝ) (a : ℝ) : unitInterval :=
  ⟨P.real {ω | a ≤ X ω}, measureReal_nonneg, measureReal_le_one⟩
theorem tailProb_def (X : Ω → ℝ) (a : ℝ) :
    tailProb P X a = ⟨P.real {ω | a ≤ X ω}, measureReal_nonneg, measureReal_le_one⟩ := rfl

@[simp, grind =]
theorem coe_tailProb (X : Ω → ℝ) (a : ℝ) : (tailProb P X a : ℝ) = P.real {ω | a ≤ X ω} := rfl

/-- The upper-tail probability function $a \mapsto P(X \ge a)$ is antitone on $\mathbb{R}$. -/
theorem antitone_tailProb (X : Ω → ℝ) : Antitone (tailProb P X) :=
  fun _ _ hab ↦ measureReal_mono fun _ hω ↦ hab.trans hω

/-- The upper-tail probability function $a \mapsto P(X \ge a)$ is Borel measurable for every
function $X : \Omega \to \mathbb{R}$, without any measurability assumption on $X$. -/
@[fun_prop]
theorem measurable_tailProb (X : Ω → ℝ) : Measurable (tailProb P X) :=
  (antitone_tailProb P X).measurable

/-- The Borel measure on $[0, 1]$ obtained by pushing forward Lebesgue measure on $\mathbb{R}$
along the upper-tail probability map $a \mapsto P(X \ge a)$. -/
noncomputable def tailPushforward (X : Ω → ℝ) : Measure unitInterval :=
  Measure.map (tailProb P X) volume
theorem tailPushforward_def (X : Ω → ℝ) :
    tailPushforward P X = Measure.map (tailProb P X) volume := rfl

@[simp, grind =]
theorem tailPushforward_apply (X : Ω → ℝ) {E : Set unitInterval} (hE : MeasurableSet E) :
    tailPushforward P X E = volume (tailProb P X ⁻¹' E) :=
  Measure.map_apply (measurable_tailProb P X) hE

end Pushforward

/-- Change-of-variable formula for integrating a nonnegative Borel-measurable function on $[0, 1]$
against the push-forward of Lebesgue measure on $\mathbb{R}$ along a measurable map
$\varphi : \mathbb{R} \to [0, 1]$. -/
theorem lintegral_map_volume_unitInterval {φ : ℝ → unitInterval} (hφ : Measurable φ)
    {f : unitInterval → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.map φ volume) = ∫⁻ a, f (φ a) ∂volume := lintegral_map hf hφ

/-- Change-of-variable formula for integrating a nonnegative Borel-measurable function on $[0, 1]$
against `tailPushforward P X`. -/
theorem lintegral_tailPushforward {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) {f : unitInterval → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(tailPushforward P X) = ∫⁻ a, f (tailProb P X a) ∂volume :=
  lintegral_map_volume_unitInterval (measurable_tailProb P X) hf

private lemma measurable_symm_unitInterval : Measurable unitInterval.symm :=
  unitInterval.continuous_symm.measurable

/-- The reverse measure $\mu^{\mathsf{R}}$ on $[0, 1]$, defined as the push-forward of $\mu$ under
the reflection $x \mapsto 1 - x$. -/
noncomputable def reverseUnitMeasure (μ : Measure unitInterval) : Measure unitInterval :=
  Measure.map unitInterval.symm μ
theorem reverseUnitMeasure_def (μ : Measure unitInterval) :
    reverseUnitMeasure μ = Measure.map unitInterval.symm μ := rfl

@[simp, grind =]
theorem reverseUnitMeasure_apply (μ : Measure unitInterval) {E : Set unitInterval}
    (hE : MeasurableSet E) : reverseUnitMeasure μ E = μ (unitInterval.symm ⁻¹' E) :=
  Measure.map_apply measurable_symm_unitInterval hE

/-- Reversing a measure on $[0, 1]$ twice recovers the original measure. -/
@[simp, grind =]
theorem reverseUnitMeasure_reverseUnitMeasure (μ : Measure unitInterval) :
    reverseUnitMeasure (reverseUnitMeasure μ) = μ := by
  rw [reverseUnitMeasure, reverseUnitMeasure,
    Measure.map_map measurable_symm_unitInterval measurable_symm_unitInterval,
    show (unitInterval.symm ∘ unitInterval.symm) = id from funext unitInterval.symm_symm,
    Measure.map_id]

/-- Lebesgue integral against the reverse measure $\mu^{\mathsf{R}}$ on $[0, 1]$. -/
theorem lintegral_reverseUnitMeasure (μ : Measure unitInterval) {f : unitInterval → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂(reverseUnitMeasure μ) = ∫⁻ x, f (unitInterval.symm x) ∂μ :=
  lintegral_map hf measurable_symm_unitInterval

/-- The symmetrized integral operator $K_c(\alpha, \beta)$ on pairs of Borel measures on $[0, 1]$,
valued in `ℝ≥0∞`:
$$K_c(\alpha, \beta) = \int_{[0, 1]} \int_{[0, 1]}
  \min\!\left\{\sqrt{1 - c}\, x y,\, \frac{(1 - x)(1 - y)}{\sqrt{1 - c}}\right\}
  \,\mathrm{d}\beta(y)\,\mathrm{d}\alpha(x).$$ -/
noncomputable def fkgKernel (c : ℝ) (α β : Measure unitInterval) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (min (Real.sqrt (1 - c) * ((x : ℝ) * (y : ℝ)))
    (((1 - (x : ℝ)) * (1 - (y : ℝ))) / Real.sqrt (1 - c))) ∂β ∂α
theorem fkgKernel_def (c : ℝ) (α β : Measure unitInterval) :
    fkgKernel c α β = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (min (Real.sqrt (1 - c) * ((x : ℝ) * (y : ℝ)))
      (((1 - (x : ℝ)) * (1 - (y : ℝ))) / Real.sqrt (1 - c))) ∂β ∂α := rfl

/-- At $c = 0$, the kernel integrand in `fkgKernel` simplifies to $\min\{x y, (1 - x)(1 - y)\}$. -/
theorem fkgKernel_zero_eq (α β : Measure unitInterval) :
    fkgKernel 0 α β = ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (min ((x : ℝ) * (y : ℝ)) ((1 - (x : ℝ)) * (1 - (y : ℝ)))) ∂β ∂α := by
  simp [fkgKernel]

/-- Evaluating $K_0(\alpha, \alpha^{\mathsf{R}})$ by pulling back along $y \mapsto 1 - y$ yields
the double integral of $\min\{x(1 - y), y(1 - x)\}$ against $\alpha \otimes \alpha$. -/
theorem fkgKernel_zero_reverseUnitMeasure_eq (α : Measure unitInterval) :
    fkgKernel 0 α (reverseUnitMeasure α) = ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (min ((x : ℝ) * (1 - (y : ℝ))) ((y : ℝ) * (1 - (x : ℝ)))) ∂α ∂α := by
  rw [fkgKernel_zero_eq]; refine lintegral_congr fun x ↦ ?_
  rw [lintegral_reverseUnitMeasure α (f := fun y : unitInterval ↦
    ENNReal.ofReal (min ((x : ℝ) * (y : ℝ)) ((1 - (x : ℝ)) * (1 - (y : ℝ))))) (by fun_prop)]
  refine lintegral_congr fun y ↦ congrArg ENNReal.ofReal ?_
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel, mul_comm ((1 : ℝ) - x)]

/-! ### Technical functions $h$ and $q$ -/

/-- The auxiliary kernel $h_c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ defined as the
negative product of derivatives
$$h_c(x, y) = -\left(\frac{\mathrm{d}}{\mathrm{d}x}\frac{x}{\sqrt{1 - c x}}\right)
  \left(\frac{\mathrm{d}}{\mathrm{d}y}\frac{1 - y}{\sqrt{1 - c y}}\right).$$ -/
noncomputable def fkgAuxH (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(deriv (fun x : ℝ ↦ x / Real.sqrt (1 - c * x)) p.1) *
    (deriv (fun y : ℝ ↦ (1 - y) / Real.sqrt (1 - c * y)) p.2)
theorem fkgAuxH_def (c : ℝ) (p : ℝ × ℝ) :
    fkgAuxH c p = -(deriv (fun x : ℝ ↦ x / Real.sqrt (1 - c * x)) p.1) *
      (deriv (fun y : ℝ ↦ (1 - y) / Real.sqrt (1 - c * y)) p.2) := rfl

private lemma one_sub_mul_pos {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx : x ≤ 1) :
    0 < 1 - c * x := by nlinarith

private lemma mul_sqrt_eq_rpow_three_halves {a : ℝ} (ha : 0 < a) :
    a * Real.sqrt a = a ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ha.le (by norm_num)]; norm_num

private lemma hasDerivAt_div_sqrt_left {c x : ℝ} (hpos : 0 < 1 - c * x) :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 - c * t))
      ((2 - c * x) / (2 * (1 - c * x) ^ (3 / 2 : ℝ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) x := by
    simpa using ((hasDerivAt_id' x).const_mul c).const_sub 1
  have hne : Real.sqrt (1 - c * x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ((hasDerivAt_id' x).div (hlin.sqrt hpos.ne') hne).congr_deriv ?_
  rw [← mul_sqrt_eq_rpow_three_halves hpos, Real.sq_sqrt hpos.le]
  field_simp [hne, hpos.ne']; rw [Real.sq_sqrt hpos.le]; ring

private lemma hasDerivAt_one_sub_div_sqrt {c y : ℝ} (hpos : 0 < 1 - c * y) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) / Real.sqrt (1 - c * t))
      (-(2 - c - c * y) / (2 * (1 - c * y) ^ (3 / 2 : ℝ))) y := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by simpa using (hasDerivAt_id' y).const_sub 1
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) y := by
    simpa using ((hasDerivAt_id' y).const_mul c).const_sub 1
  have hne : Real.sqrt (1 - c * y) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine (hnum.div (hlin.sqrt hpos.ne') hne).congr_deriv ?_
  rw [← mul_sqrt_eq_rpow_three_halves hpos, Real.sq_sqrt hpos.le]
  field_simp [hne, hpos.ne']; rw [Real.sq_sqrt hpos.le]; ring

/-- Explicit rational-power formula for `fkgAuxH` on $[0, 1] \times [0, 1]$ when $c \in [0, 1)$. -/
theorem fkgAuxH_eq_explicit {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    fkgAuxH c (x, y) =
      (2 - c * x) * (2 - c - c * y) /
        (4 * (1 - c * x) ^ (3 / 2 : ℝ) * (1 - c * y) ^ (3 / 2 : ℝ)) := by
  rw [fkgAuxH, (hasDerivAt_div_sqrt_left (one_sub_mul_pos hc0 hc1 hx.2)).deriv,
    (hasDerivAt_one_sub_div_sqrt (one_sub_mul_pos hc0 hc1 hy.2)).deriv]
  ring

/-- For $c \in [0, 1)$, the auxiliary kernel `fkgAuxH c` is continuous on $[0, 1] \times [0, 1]$. -/
theorem continuousOn_fkgAuxH {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ContinuousOn (fkgAuxH c) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ (2 - c * p.1) * (2 - c - c * p.2) /
      (4 * (1 - c * p.1) ^ (3 / 2 : ℝ) * (1 - c * p.2) ^ (3 / 2 : ℝ)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const (by fun_prop) fun p hp ↦
        Or.inl (one_sub_mul_pos hc0 hc1 hp.1.2).ne'))
      (ContinuousOn.rpow_const (by fun_prop) fun p hp ↦
        Or.inl (one_sub_mul_pos hc0 hc1 hp.2.2).ne')) fun p hp ↦ ?_
    have hxpos := Real.rpow_pos_of_pos (one_sub_mul_pos hc0 hc1 hp.1.2) (3 / 2 : ℝ)
    have hypos := Real.rpow_pos_of_pos (one_sub_mul_pos hc0 hc1 hp.2.2) (3 / 2 : ℝ)
    positivity
  exact hg.congr fun ⟨x, y⟩ hp ↦ fkgAuxH_eq_explicit hc0 hc1 hp.1 hp.2

/-- For $c \in [0, 1)$, `fkgAuxH c (x, y)` is nonnegative on $[0, 1] \times [0, 1]$. -/
theorem fkgAuxH_nonneg {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ fkgAuxH c (x, y) := by
  rw [fkgAuxH_eq_explicit hc0 hc1 hx hy]
  have hxpos := Real.rpow_pos_of_pos (one_sub_mul_pos hc0 hc1 hx.2) (3 / 2 : ℝ)
  have hypos := Real.rpow_pos_of_pos (one_sub_mul_pos hc0 hc1 hy.2) (3 / 2 : ℝ)
  have h1 : 0 ≤ 2 - c * x := by nlinarith [hx.2]
  have h2 : 0 ≤ 2 - c - c * y := by nlinarith [hy.2]
  positivity

private lemma continuousOn_deriv_div_sqrt_left {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ContinuousOn (deriv (fun r : ℝ ↦ r / Real.sqrt (1 - c * r))) (Set.Icc 0 1) := by
  have hg : ContinuousOn (fun r ↦ (2 - c * r) / (2 * (1 - c * r) ^ (3 / 2 : ℝ))) (Set.Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl (one_sub_mul_pos hc0 hc1 hr.2).ne'))
      fun r hr ↦ ?_
    have : 0 < (1 - c * r) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (one_sub_mul_pos hc0 hc1 hr.2) _
    positivity
  exact hg.congr fun r hr ↦ (hasDerivAt_div_sqrt_left (one_sub_mul_pos hc0 hc1 hr.2)).deriv

private lemma continuousOn_deriv_one_sub_div_sqrt {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ContinuousOn (deriv (fun s : ℝ ↦ (1 - s) / Real.sqrt (1 - c * s))) (Set.Icc 0 1) := by
  have hg : ContinuousOn (fun s ↦ -(2 - c - c * s) / (2 * (1 - c * s) ^ (3 / 2 : ℝ)))
      (Set.Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (one_sub_mul_pos hc0 hc1 hs.2).ne'))
      fun s hs ↦ ?_
    have : 0 < (1 - c * s) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (one_sub_mul_pos hc0 hc1 hs.2) _
    positivity
  exact hg.congr fun s hs ↦ (hasDerivAt_one_sub_div_sqrt (one_sub_mul_pos hc0 hc1 hs.2)).deriv

private lemma integral_fkgAuxH_inner {c y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) :
    (∫ s in y..(1 : ℝ), fkgAuxH c (r, s)) =
      deriv (fun t : ℝ ↦ t / Real.sqrt (1 - c * t)) r * ((1 - y) / Real.sqrt (1 - c * y)) := by
  simp_rw [fkgAuxH_def, intervalIntegral.integral_const_mul]
  have hs_sub : Set.Icc y (1 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hy.1 le_rfl
  have hsub : Set.uIcc y (1 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by rw [Set.uIcc_of_le hy.2]; exact hs_sub
  have hderiv : ∀ s ∈ Set.uIcc y (1 : ℝ), HasDerivAt (fun t : ℝ ↦ (1 - t) / Real.sqrt (1 - c * t))
      (deriv (fun t : ℝ ↦ (1 - t) / Real.sqrt (1 - c * t)) s) s := fun s hs ↦ by
    have hpos := one_sub_mul_pos hc0 hc1 (hsub hs).2
    simpa [(hasDerivAt_one_sub_div_sqrt hpos).deriv] using hasDerivAt_one_sub_div_sqrt hpos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuousOn_deriv_one_sub_div_sqrt hc0 hc1).mono hs_sub).intervalIntegrable_of_Icc hy.2)]
  simp only [sub_self, zero_div, zero_sub]; ring

/-- Iterated interval integral of `fkgAuxH` over $[0, x] \times [y, 1]$ for $x, y \in [0, 1]$ and
$c \in [0, 1)$. -/
theorem integral_fkgAuxH_eq {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ r in (0 : ℝ)..x, ∫ s in y..(1 : ℝ), fkgAuxH c (r, s)) =
      x * (1 - y) / Real.sqrt ((1 - c * x) * (1 - c * y)) := by
  simp_rw [integral_fkgAuxH_inner hc0 hc1 hy, intervalIntegral.integral_mul_const]
  have hr_sub : Set.Icc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl hx.2
  have hsubx : Set.uIcc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx.1]; exact hr_sub
  have hderivx : ∀ r ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 - c * t))
        (deriv (fun t : ℝ ↦ t / Real.sqrt (1 - c * t)) r) r := by
    intro r hr
    have hpos := one_sub_mul_pos hc0 hc1 (hsubx hr).2
    simpa [(hasDerivAt_div_sqrt_left hpos).deriv] using hasDerivAt_div_sqrt_left hpos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivx
    (((continuousOn_deriv_div_sqrt_left hc0 hc1).mono hr_sub).intervalIntegrable_of_Icc hx.1)]
  have hx0 : 0 ≤ 1 - c * x := (one_sub_mul_pos hc0 hc1 hx.2).le
  rw [Real.sqrt_mul hx0]
  simp only [zero_div, sub_zero, div_mul_div_comm]

/-- Iterated Lebesgue set integral (`lintegral`) of `ENNReal.ofReal (fkgAuxH c (r, s))` over
$[0, x] \times [y, 1]$ for $x, y \in [0, 1]$ and $c \in [0, 1)$. -/
theorem setLIntegral_fkgAuxH_eq {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ r in Set.Icc (0 : ℝ) x, ∫⁻ s in Set.Icc y (1 : ℝ),
        ENNReal.ofReal (fkgAuxH c (r, s))) =
      ENNReal.ofReal (x * (1 - y) / Real.sqrt ((1 - c * x) * (1 - c * y))) := by
  have hcont := continuousOn_fkgAuxH hc0 hc1
  have hr_sub : Set.Icc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl hx.2
  have hs_sub : Set.Icc y (1 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hy.1 le_rfl
  rw [← integral_fkgAuxH_eq hc0 hc1 hx hy]
  have hinner_eq : ∀ r ∈ Set.Icc (0 : ℝ) x,
      (∫⁻ s in Set.Icc y (1 : ℝ), ENNReal.ofReal (fkgAuxH c (r, s))) =
        ENNReal.ofReal (∫ s in y..(1 : ℝ), fkgAuxH c (r, s)) := by
    intro r hr
    have hs_cont : ContinuousOn (fun s ↦ fkgAuxH c (r, s)) (Set.Icc y 1) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hr_sub hr, hs_sub hs⟩
    have hs_nn : 0 ≤ᵐ[volume.restrict (Set.Icc y 1)] fun s ↦ fkgAuxH c (r, s) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact fkgAuxH_nonneg hc0 hc1 (hr_sub hr) (hs_sub hs)
    rw [intervalIntegral.integral_of_le hy.2, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ofReal_integral_eq_lintegral_ofReal hs_cont.integrableOn_Icc hs_nn]
  rw [setLIntegral_congr_fun measurableSet_Icc fun r hr ↦ hinner_eq r hr]
  have houter_cont : ContinuousOn (fun r ↦ ∫ s in y..(1 : ℝ), fkgAuxH c (r, s)) (Set.Icc 0 x) := by
    simp_rw [integral_fkgAuxH_inner hc0 hc1 hy]
    exact ((continuousOn_deriv_div_sqrt_left hc0 hc1).mono hr_sub).mul continuousOn_const
  have houter_nn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 x)]
      fun r ↦ ∫ s in y..(1 : ℝ), fkgAuxH c (r, s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact intervalIntegral.integral_nonneg hy.2 fun s hs ↦
      fkgAuxH_nonneg hc0 hc1 (hr_sub hr) (hs_sub hs)
  rw [intervalIntegral.integral_of_le hx.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ofReal_integral_eq_lintegral_ofReal houter_cont.integrableOn_Icc houter_nn]

/-- The fractional-linear involution $q_c(x) = (1 - x) / (1 - c x)$ on $[0, 1]$. -/
noncomputable def fkgInvolution (c : ℝ) (x : ℝ) : ℝ := (1 - x) / (1 - c * x)

theorem fkgInvolution_def (c : ℝ) (x : ℝ) : fkgInvolution c x = (1 - x) / (1 - c * x) := rfl

/-- For $c \in [0, 1)$, `fkgInvolution c` maps $[0, 1]$ into $[0, 1]$. -/
theorem fkgInvolution_mem_Icc {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : fkgInvolution c x ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < 1 - c * x := one_sub_mul_pos hc0 hc1 hx.2
  rw [fkgInvolution, Set.mem_Icc, div_nonneg_iff, div_le_one hpos]
  exact ⟨Or.inl ⟨by linarith [hx.2], hpos.le⟩, by nlinarith [hx.1]⟩

/-- For $c \in [0, 1)$, `fkgInvolution c` is continuous on $[0, 1]$. -/
theorem continuousOn_fkgInvolution {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ContinuousOn (fkgInvolution c) (Set.Icc (0 : ℝ) 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx ↦ (one_sub_mul_pos hc0 hc1 hx.2).ne'

/-- For $c \in [0, 1)$, `fkgInvolution c` is antitone on $[0, 1]$. -/
theorem antitoneOn_fkgInvolution {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    AntitoneOn (fkgInvolution c) (Set.Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
  rw [fkgInvolution, fkgInvolution,
    div_le_div_iff₀ (one_sub_mul_pos hc0 hc1 hy.2) (one_sub_mul_pos hc0 hc1 hx.2)]
  nlinarith

private lemma one_sub_fkgInvolution_eq {c x : ℝ} (hxpos : 1 - c * x ≠ 0) :
    1 - fkgInvolution c x = (1 - c) * x / (1 - c * x) := by
  rw [fkgInvolution, one_sub_div hxpos]; congr 1; ring

private lemma one_sub_mul_fkgInvolution_eq {c x : ℝ} (hxpos : 1 - c * x ≠ 0) :
    1 - c * fkgInvolution c x = (1 - c) / (1 - c * x) := by
  rw [fkgInvolution, mul_div_assoc', one_sub_div hxpos]; congr 1; ring

/-- For $c \in [0, 1)$ and $x \in [0, 1]$, `fkgInvolution c` is an involution:
$q_c(q_c(x)) = x$. -/
theorem fkgInvolution_involutive {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : fkgInvolution c (fkgInvolution c x) = x := by
  have hxpos : 1 - c * x ≠ 0 := (one_sub_mul_pos hc0 hc1 hx.2).ne'
  rw [fkgInvolution_def, one_sub_fkgInvolution_eq hxpos, one_sub_mul_fkgInvolution_eq hxpos,
    div_div_div_cancel_right₀ hxpos, mul_div_cancel_left₀ x (sub_pos.mpr hc1).ne']

/-- First square-root transformation identity for `fkgInvolution`:
$$\frac{x}{\sqrt{1 - c x}}
  = \frac{1}{\sqrt{1 - c}} \cdot \frac{1 - q_c(x)}{\sqrt{1 - c\, q_c(x)}}.$$ -/
theorem div_sqrt_one_sub_mul_eq_fkgInvolution {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x / Real.sqrt (1 - c * x) = (1 / Real.sqrt (1 - c)) *
      ((1 - fkgInvolution c x) / Real.sqrt (1 - c * fkgInvolution c x)) := by
  have hc : 0 < 1 - c := sub_pos.mpr hc1
  have hxpos : 0 < 1 - c * x := one_sub_mul_pos hc0 hc1 hx.2
  rw [one_sub_fkgInvolution_eq hxpos.ne', one_sub_mul_fkgInvolution_eq hxpos.ne',
    Real.sqrt_div hc.le]
  have hsc : Real.sqrt (1 - c) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsx : Real.sqrt (1 - x * c) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hsc, hsx, hxpos.ne', show 1 - x * c ≠ 0 by linarith]
  rw [Real.sq_sqrt hc.le, Real.sq_sqrt (by linarith : 0 ≤ 1 - x * c)]

/-- Second square-root transformation identity for `fkgInvolution`:
$$\frac{1}{\sqrt{1 - c}} \cdot \frac{1 - y}{\sqrt{1 - c y}}
  = \frac{q_c(y)}{\sqrt{1 - c\, q_c(y)}}.$$ -/
theorem one_sub_div_sqrt_eq_fkgInvolution {c y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (1 / Real.sqrt (1 - c)) * ((1 - y) / Real.sqrt (1 - c * y)) =
      fkgInvolution c y / Real.sqrt (1 - c * fkgInvolution c y) := by
  have h := div_sqrt_one_sub_mul_eq_fkgInvolution hc0 hc1 (fkgInvolution_mem_Icc hc0 hc1 hy)
  rwa [fkgInvolution_involutive hc0 hc1 hy, eq_comm] at h

/-- Symmetry identity for `fkgInvolution` on $[0, 1] \times [0, 1]$:
$$\frac{x (1 - y)}{\sqrt{(1 - c x)(1 - c y)}}
  = \frac{q_c(y) (1 - q_c(x))}{\sqrt{(1 - c\, q_c(x))(1 - c\, q_c(y))}}.$$ -/
theorem fkgInvolution_symm_identity {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    x * (1 - y) / Real.sqrt ((1 - c * x) * (1 - c * y)) =
      fkgInvolution c y * (1 - fkgInvolution c x) /
        Real.sqrt ((1 - c * fkgInvolution c x) * (1 - c * fkgInvolution c y)) := by
  rw [Real.sqrt_mul (one_sub_mul_pos hc0 hc1 hx.2).le,
    Real.sqrt_mul (one_sub_mul_pos hc0 hc1 (fkgInvolution_mem_Icc hc0 hc1 hx).2).le,
    ← div_mul_div_comm, div_sqrt_one_sub_mul_eq_fkgInvolution hc0 hc1 hx]
  calc (1 / Real.sqrt (1 - c) *
        ((1 - fkgInvolution c x) / Real.sqrt (1 - c * fkgInvolution c x))) *
        ((1 - y) / Real.sqrt (1 - c * y))
      = ((1 - fkgInvolution c x) / Real.sqrt (1 - c * fkgInvolution c x)) *
          (1 / Real.sqrt (1 - c) * ((1 - y) / Real.sqrt (1 - c * y))) := by ring
    _ = fkgInvolution c y * (1 - fkgInvolution c x) /
          (Real.sqrt (1 - c * fkgInvolution c x) * Real.sqrt (1 - c * fkgInvolution c y)) := by
        rw [one_sub_div_sqrt_eq_fkgInvolution hc0 hc1 hy, div_mul_div_comm,
          mul_comm (1 - fkgInvolution c x)]

/-! ### Symmetric kernel Cauchy-Schwarz inequality -/

private def openUnitSet : Set unitInterval := {x : unitInterval | 0 < (x : ℝ) ∧ (x : ℝ) < 1}

private lemma measurableSet_openUnitSet : MeasurableSet openUnitSet :=
  ((isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)).measurableSet

private lemma eq_zero_or_eq_one_of_not_mem_openUnitSet {x : unitInterval} (hx : x ∉ openUnitSet) :
    (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
  simp only [openUnitSet, Set.mem_ofPred_eq] at hx
  push Not at hx
  rcases le_or_gt (x : ℝ) 0 with h0 | h0
  · exact Or.inl (le_antisymm h0 x.2.1)
  · exact Or.inr (le_antisymm x.2.2 (hx h0))

private lemma lintegral_lintegral_restrict_openUnitSet (α β : Measure unitInterval)
    {F : unitInterval → unitInterval → ℝ≥0∞}
    (hF_left : ∀ x ∉ openUnitSet, ∀ y, F x y = 0)
    (hF_right : ∀ x, ∀ y ∉ openUnitSet, F x y = 0) :
    (∫⁻ x, ∫⁻ y, F x y ∂β ∂α) =
      ∫⁻ x, ∫⁻ y, F x y ∂(β.restrict openUnitSet) ∂(α.restrict openUnitSet) := by
  have hinner : ∀ x, (∫⁻ y, F x y ∂(β.restrict openUnitSet)) = ∫⁻ y, F x y ∂β := fun x ↦ by
    rw [← lintegral_indicator measurableSet_openUnitSet]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ openUnitSet
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy, hF_right x y hy]
  simp_rw [hinner, ← lintegral_indicator measurableSet_openUnitSet]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ openUnitSet
  · exact (Set.indicator_of_mem hx (fun x ↦ ∫⁻ y, F x y ∂β)).symm
  · rw [Set.indicator_of_notMem hx (fun x ↦ ∫⁻ y, F x y ∂β)]; simp [hF_left x hx]

private lemma fkgKernel_restrict_openUnitSet (c : ℝ) (α β : Measure unitInterval) :
    fkgKernel c α β = fkgKernel c (α.restrict openUnitSet) (β.restrict openUnitSet) :=
  lintegral_lintegral_restrict_openUnitSet α β
    (fun _ hx _ ↦ by rcases eq_zero_or_eq_one_of_not_mem_openUnitSet hx with h | h <;> simp [h])
    (fun _ _ hy ↦ by rcases eq_zero_or_eq_one_of_not_mem_openUnitSet hy with h | h <;> simp [h])

private lemma fkgKernel_zero_reverse_eq_restrict_openUnitSet (α : Measure unitInterval) :
    fkgKernel 0 α (reverseUnitMeasure α) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (min ((x : ℝ) * (1 - (y : ℝ))) ((y : ℝ) * (1 - (x : ℝ))))
        ∂(α.restrict openUnitSet) ∂(α.restrict openUnitSet) :=
  (fkgKernel_zero_reverseUnitMeasure_eq α).trans <| lintegral_lintegral_restrict_openUnitSet α α
    (fun _ hx _ ↦ by rcases eq_zero_or_eq_one_of_not_mem_openUnitSet hx with h | h <;> simp [h])
    (fun _ _ hy ↦ by rcases eq_zero_or_eq_one_of_not_mem_openUnitSet hy with h | h <;> simp [h])

private def innerUnitSet (n : ℕ) : Set unitInterval :=
  {x : unitInterval | 1 / ((n : ℝ) + 3) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 - 1 / ((n : ℝ) + 3)}

private lemma measurableSet_innerUnitSet (n : ℕ) : MeasurableSet (innerUnitSet n) :=
  ((isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)).measurableSet

private lemma innerUnitSet_subset_openUnitSet (n : ℕ) :
    innerUnitSet n ⊆ openUnitSet := fun _ hx ↦ by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
  exact ⟨lt_of_lt_of_le hpos hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩

private lemma iUnion_innerUnitSet : (⋃ n : ℕ, innerUnitSet n) = openUnitSet := by
  ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨n, hn⟩ ↦ innerUnitSet_subset_openUnitSet n hn, fun hx ↦ ?_⟩
  let δ : ℝ := min (x : ℝ) (1 - (x : ℝ))
  have hδ : 0 < δ := lt_min hx.1 (sub_pos.mpr hx.2)
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / δ)
  have hinv : 1 / ((n : ℝ) + 3) < δ := (one_div_lt hδ (by positivity)).mp (by linarith)
  exact ⟨n, (hinv.trans_le (min_le_left _ _)).le,
    by linarith [hinv.trans_le (min_le_right (x : ℝ) (1 - (x : ℝ)))]⟩

private lemma mul_measure_innerUnitSet_le (α : Measure unitInterval) (n : ℕ) :
    (ENNReal.ofReal ((1 / ((n : ℝ) + 3)) ^ 2) * α (innerUnitSet n)) * α (innerUnitSet n) ≤
      fkgKernel 0 α (reverseUnitMeasure α) := by
  let ε : ℝ := 1 / ((n : ℝ) + 3)
  let m₀ : unitInterval → unitInterval → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal (min ((x : ℝ) * (1 - (y : ℝ))) ((y : ℝ) * (1 - (x : ℝ))))
  have hε : 0 < ε := by positivity
  have hpt : ∀ x ∈ innerUnitSet n, ∀ y ∈ innerUnitSet n, ENNReal.ofReal (ε ^ 2) ≤ m₀ x y :=
    fun x hx y hy ↦ by
      refine ENNReal.ofReal_le_ofReal (le_min ?_ ?_)
      · nlinarith [hx.1, hy.2]
      · nlinarith [hy.1, hx.2]
  have hinner : ∀ x ∈ innerUnitSet n,
      ENNReal.ofReal (ε ^ 2) * α (innerUnitSet n) ≤ ∫⁻ y, m₀ x y ∂α := fun x hx ↦
    (setLIntegral_const (innerUnitSet n) _).symm.le.trans <|
      (setLIntegral_mono' (measurableSet_innerUnitSet n) fun y hy ↦ hpt x hx y hy).trans
        (setLIntegral_le_lintegral (innerUnitSet n) _)
  rw [fkgKernel_zero_reverseUnitMeasure_eq]
  exact (setLIntegral_const (innerUnitSet n) _).symm.le.trans <|
    (setLIntegral_mono' (measurableSet_innerUnitSet n) hinner).trans
      (setLIntegral_le_lintegral (innerUnitSet n) _)

private lemma restrict_openUnitSet_eq_zero_of_fkgKernel_eq_zero {α : Measure unitInterval}
    (h0 : fkgKernel 0 α (reverseUnitMeasure α) = 0) :
    α.restrict openUnitSet = 0 := by
  rw [Measure.restrict_eq_zero, ← iUnion_innerUnitSet]
  refine measure_iUnion_null fun n ↦ ?_
  have hle := mul_measure_innerUnitSet_le α n
  rw [h0, nonpos_iff_eq_zero, mul_eq_zero, mul_eq_zero] at hle
  have hc_ne : ENNReal.ofReal ((1 / ((n : ℝ) + 3)) ^ 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  rcases hle with (hc | hn) | hn
  · exact absurd hc hc_ne
  · exact hn
  · exact hn

private lemma sigmaFinite_restrict_openUnitSet_of_fkgKernel_lt_top {α : Measure unitInterval}
    (hlt : fkgKernel 0 α (reverseUnitMeasure α) < ⊤) :
    SigmaFinite (α.restrict openUnitSet) := by
  refine ⟨⟨⟨fun n ↦ innerUnitSet n ∪ openUnitSetᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [Measure.restrict_apply ((measurableSet_innerUnitSet n).union
      measurableSet_openUnitSet.compl), Set.union_inter_distrib_right, Set.compl_inter_self,
      Set.union_empty, Set.inter_eq_left.mpr (innerUnitSet_subset_openUnitSet n)]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hle := mul_measure_innerUnitSet_le α n
    have hc_ne : ENNReal.ofReal ((1 / ((n : ℝ) + 3)) ^ 2) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    rw [htop, ENNReal.mul_top hc_ne, ENNReal.top_mul ENNReal.top_ne_zero, top_le_iff] at hle
    exact hlt.ne hle
  · rw [← Set.iUnion_union, iUnion_innerUnitSet, Set.union_compl_self]

private noncomputable def fkgTriangleWeight (c : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}.indicator
    (fun q ↦ ENNReal.ofReal (fkgAuxH c q)) p

private lemma measurableSet_fkgTriangle :
    MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1} :=
  ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))).measurableSet

private lemma measurable_fkgTriangleWeight {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Measurable (fkgTriangleWeight c) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal
      ((2 - c * q.1) * (2 - c - c * q.2) /
        (4 * (1 - c * q.1) ^ (3 / 2 : ℝ) * (1 - c * q.2) ^ (3 / 2 : ℝ)))
  have hg_meas : Measurable g := by fun_prop
  have hEq : fkgTriangleWeight c =
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}.indicator g := by
    ext ⟨r, s⟩
    by_cases h : (r, s) ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}
    · rw [fkgTriangleWeight, Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact congrArg ENNReal.ofReal
        (fkgAuxH_eq_explicit hc0 hc1 ⟨h.1, h.2.1.trans h.2.2⟩ ⟨h.1.trans h.2.1, h.2.2⟩)
    · rw [fkgTriangleWeight, Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  rw [hEq]
  exact hg_meas.indicator measurableSet_fkgTriangle

private lemma lintegral_fkgTriangleWeight_indicator {c u v : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : u ≤ v) :
    (∫⁻ p : ℝ × ℝ, fkgTriangleWeight c p *
        {p : ℝ × ℝ | p.1 ≤ u ∧ v ≤ p.2}.indicator 1 p ∂(volume.prod volume)) =
      ENNReal.ofReal (u * (1 - v) / Real.sqrt ((1 - c * u) * (1 - c * v))) := by
  let rect : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) u ×ˢ Set.Icc v (1 : ℝ)
  have hpt : (fun p : ℝ × ℝ ↦
      fkgTriangleWeight c p * {p : ℝ × ℝ | p.1 ≤ u ∧ v ≤ p.2}.indicator 1 p) =
      rect.indicator (fkgTriangleWeight c) := by
    ext ⟨r, s⟩
    by_cases hrs : (r, s) ∈ rect
    · have htri : 0 ≤ r ∧ r ≤ s ∧ s ≤ 1 := ⟨hrs.1.1, hrs.1.2.trans (huv.trans hrs.2.1), hrs.2.2⟩
      simp [fkgTriangleWeight, rect, htri, hrs.1.2, hrs.2.1]
    · rw [Set.indicator_of_notMem hrs]
      by_cases htri : 0 ≤ r ∧ r ≤ s ∧ s ≤ 1
      · have hind : ¬ (r ≤ u ∧ v ≤ s) := fun h ↦ hrs ⟨⟨htri.1, h.1⟩, ⟨h.2, htri.2.2⟩⟩
        simp [fkgTriangleWeight, htri, hind]
      · simp [fkgTriangleWeight, htri]
  rw [hpt, lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc),
    setLIntegral_prod _ (measurable_fkgTriangleWeight hc0 hc1).aemeasurable,
    ← setLIntegral_fkgAuxH_eq hc0 hc1 hu hv]
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr ↦
    setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  exact Set.indicator_of_mem (s := {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1})
    ⟨hr.1, hr.2.trans (huv.trans hs.1), hs.2⟩ _

private noncomputable def fkgIntervalMass (c : ℝ) (μ : Measure unitInterval)
    (φ : unitInterval → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ x, {x : unitInterval | p.1 ≤ φ x ∧ φ x ≤ p.2}.indicator
    (fun x ↦ ENNReal.ofReal (Real.sqrt (1 - c * (x : ℝ)))) x ∂μ

private lemma measurable_fkgIntervalIntegrand (c : ℝ) {φ : unitInterval → ℝ} (hφ : Measurable φ) :
    Measurable fun q : (ℝ × ℝ) × unitInterval ↦
      {x : unitInterval | q.1.1 ≤ φ x ∧ φ x ≤ q.1.2}.indicator
        (fun x ↦ ENNReal.ofReal (Real.sqrt (1 - c * (x : ℝ)))) q.2 := by
  have hset : MeasurableSet {q : (ℝ × ℝ) × unitInterval | q.1.1 ≤ φ q.2 ∧ φ q.2 ≤ q.1.2} :=
    (measurableSet_le (measurable_fst.comp measurable_fst) (hφ.comp measurable_snd)).inter
      (measurableSet_le (hφ.comp measurable_snd) (measurable_snd.comp measurable_fst))
  have hval : Measurable fun q : (ℝ × ℝ) × unitInterval ↦
      ENNReal.ofReal (Real.sqrt (1 - c * (q.2 : ℝ))) := by fun_prop
  have hEq : (fun q : (ℝ × ℝ) × unitInterval ↦
      {x : unitInterval | q.1.1 ≤ φ x ∧ φ x ≤ q.1.2}.indicator
        (fun x ↦ ENNReal.ofReal (Real.sqrt (1 - c * (x : ℝ)))) q.2) =
      {q : (ℝ × ℝ) × unitInterval | q.1.1 ≤ φ q.2 ∧ φ q.2 ≤ q.1.2}.indicator
        (fun q ↦ ENNReal.ofReal (Real.sqrt (1 - c * (q.2 : ℝ)))) := by
    ext ⟨⟨r, s⟩, x⟩; by_cases h : r ≤ φ x ∧ φ x ≤ s <;> simp [h]
  rw [hEq]; exact hval.indicator hset

private lemma measurable_fkgIntervalMass (c : ℝ) (μ : Measure unitInterval) [SFinite μ]
    {φ : unitInterval → ℝ} (hφ : Measurable φ) : Measurable (fkgIntervalMass c μ φ) :=
  (measurable_fkgIntervalIntegrand c hφ).lintegral_prod_right'

private lemma lintegral_fkgTriangleWeight_mul_intervalMass {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (μ₁ μ₂ : Measure unitInterval) [SigmaFinite μ₁] [SigmaFinite μ₂]
    {φ₁ φ₂ : unitInterval → ℝ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (hφ₁_mem : ∀ x, φ₁ x ∈ Set.Icc (0 : ℝ) 1) (hφ₂_mem : ∀ y, φ₂ y ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ p : ℝ × ℝ,
        fkgTriangleWeight c p * (fkgIntervalMass c μ₁ φ₁ p * fkgIntervalMass c μ₂ φ₂ p)
        ∂(volume.prod volume)) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.sqrt (1 - c * (x : ℝ)) * Real.sqrt (1 - c * (y : ℝ)) *
        (min (φ₁ x) (φ₂ y) * (1 - max (φ₁ x) (φ₂ y)) /
          Real.sqrt ((1 - c * min (φ₁ x) (φ₂ y)) * (1 - c * max (φ₁ x) (φ₂ y))))) ∂μ₂ ∂μ₁ := by
  let g₁ : (ℝ × ℝ) → unitInterval → ℝ≥0∞ := fun p x ↦
    {x : unitInterval | p.1 ≤ φ₁ x ∧ φ₁ x ≤ p.2}.indicator
      (fun x ↦ ENNReal.ofReal (Real.sqrt (1 - c * (x : ℝ)))) x
  let g₂ : (ℝ × ℝ) → unitInterval → ℝ≥0∞ := fun p y ↦
    {y : unitInterval | p.1 ≤ φ₂ y ∧ φ₂ y ≤ p.2}.indicator
      (fun y ↦ ENNReal.ofReal (Real.sqrt (1 - c * (y : ℝ)))) y
  have hg₁_meas : Measurable (Function.uncurry g₁) := measurable_fkgIntervalIntegrand c hφ₁
  have hg₂_meas : Measurable (Function.uncurry g₂) := measurable_fkgIntervalIntegrand c hφ₂
  have hw_meas : Measurable (fkgTriangleWeight c) := measurable_fkgTriangleWeight hc0 hc1
  have hprod_eq : ∀ p : ℝ × ℝ,
      fkgTriangleWeight c p * (fkgIntervalMass c μ₁ φ₁ p * fkgIntervalMass c μ₂ φ₂ p) =
        ∫⁻ x, (∫⁻ y, fkgTriangleWeight c p * (g₁ p x * g₂ p y) ∂μ₂) ∂μ₁ := fun p ↦ by
    have hm₁ : Measurable (g₁ p) := hg₁_meas.of_uncurry_left
    have hm₂ : Measurable (g₂ p) := hg₂_meas.of_uncurry_left
    have hinner_meas : Measurable fun x ↦ ∫⁻ y, g₁ p x * g₂ p y ∂μ₂ :=
      (Measurable.mul (hm₁.comp measurable_fst) (hm₂.comp measurable_snd)).lintegral_prod_right'
    rw [fkgIntervalMass, fkgIntervalMass, ← lintegral_mul_const _ hm₁,
      lintegral_congr fun x ↦ (lintegral_const_mul (g₁ p x) hm₂).symm,
      ← lintegral_const_mul _ hinner_meas]
    exact lintegral_congr fun x ↦ (lintegral_const_mul _ (hm₂.const_mul _)).symm
  simp_rw [hprod_eq]
  have hswap1_meas : AEMeasurable (Function.uncurry fun (p : ℝ × ℝ) (x : unitInterval) ↦
      ∫⁻ y, fkgTriangleWeight c p * (g₁ p x * g₂ p y) ∂μ₂) ((volume.prod volume).prod μ₁) :=
    ((hw_meas.comp (measurable_fst.comp measurable_fst)).mul ((hg₁_meas.comp measurable_fst).mul
      (hg₂_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)))).lintegral_prod_right'.aemeasurable
  rw [lintegral_lintegral_swap hswap1_meas]
  refine lintegral_congr fun x ↦ ?_
  have hswap2_meas : AEMeasurable (Function.uncurry fun (p : ℝ × ℝ) (y : unitInterval) ↦
      fkgTriangleWeight c p * (g₁ p x * g₂ p y)) ((volume.prod volume).prod μ₂) :=
    ((hw_meas.comp measurable_fst).mul
      (((hg₁_meas.comp (measurable_id.prodMk measurable_const)).comp measurable_fst).mul
        hg₂_meas)).aemeasurable
  rw [lintegral_lintegral_swap hswap2_meas]
  refine lintegral_congr fun y ↦ ?_
  let cx : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (1 - c * (x : ℝ)))
  let cy : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (1 - c * (y : ℝ)))
  have hpt : ∀ p : ℝ × ℝ, fkgTriangleWeight c p * (g₁ p x * g₂ p y) = (cx * cy) *
      (fkgTriangleWeight c p *
        {p : ℝ × ℝ | p.1 ≤ min (φ₁ x) (φ₂ y) ∧ max (φ₁ x) (φ₂ y) ≤ p.2}.indicator 1 p) := by
    intro ⟨r, s⟩
    by_cases h1 : x ∈ {x : unitInterval | r ≤ φ₁ x ∧ φ₁ x ≤ s}
    · by_cases h2 : y ∈ {y : unitInterval | r ≤ φ₂ y ∧ φ₂ y ≤ s}
      · have hm : (r, s) ∈ {p : ℝ × ℝ | p.1 ≤ min (φ₁ x) (φ₂ y) ∧ max (φ₁ x) (φ₂ y) ≤ p.2} :=
          ⟨le_min h1.1 h2.1, max_le h1.2 h2.2⟩
        dsimp only [g₁, g₂]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hm,
          Pi.one_apply, mul_one]; dsimp only [cx, cy]; ring
      · have hm : (r, s) ∉ {p : ℝ × ℝ | p.1 ≤ min (φ₁ x) (φ₂ y) ∧ max (φ₁ x) (φ₂ y) ≤ p.2} :=
          fun h ↦ h2 ⟨h.1.trans (min_le_right _ _), (le_max_right _ _).trans h.2⟩
        dsimp only [g₁, g₂]; rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem hm]
        simp only [mul_zero]
    · have hm : (r, s) ∉ {p : ℝ × ℝ | p.1 ≤ min (φ₁ x) (φ₂ y) ∧ max (φ₁ x) (φ₂ y) ≤ p.2} :=
        fun h ↦ h1 ⟨h.1.trans (min_le_left _ _), (le_max_left _ _).trans h.2⟩
      dsimp only [g₁, g₂]; rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hm]
      simp only [zero_mul, mul_zero]
  simp_rw [hpt]
  have hind_meas : Measurable fun p : ℝ × ℝ ↦ fkgTriangleWeight c p *
      {p : ℝ × ℝ | p.1 ≤ min (φ₁ x) (φ₂ y) ∧ max (φ₁ x) (φ₂ y) ≤ p.2}.indicator 1 p :=
    hw_meas.mul (measurable_const.indicator ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd)).measurableSet)
  have hu_mem : min (φ₁ x) (φ₂ y) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (hφ₁_mem x).1 (hφ₂_mem y).1, (min_le_left _ _).trans (hφ₁_mem x).2⟩
  have hv_mem : max (φ₁ x) (φ₂ y) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hφ₁_mem x).1.trans (le_max_left _ _), max_le (hφ₁_mem x).2 (hφ₂_mem y).2⟩
  rw [lintegral_const_mul _ hind_meas,
    lintegral_fkgTriangleWeight_indicator hc0 hc1 hu_mem hv_mem min_le_max,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

private lemma sqrt_mul_le_div_sqrt_iff {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 - c) * (x * y) ≤ (1 - x) * (1 - y) / Real.sqrt (1 - c) ↔
      x ≤ fkgInvolution c y := by
  have hc : 0 < 1 - c := sub_pos.mpr hc1
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hc), fkgInvolution_def,
    le_div_iff₀ (one_sub_mul_pos hc0 hc1 hy.2)]
  have hmul : Real.sqrt (1 - c) * (x * y) * Real.sqrt (1 - c) = (1 - c) * (x * y) := by
    calc Real.sqrt (1 - c) * (x * y) * Real.sqrt (1 - c)
        = (Real.sqrt (1 - c) * Real.sqrt (1 - c)) * (x * y) := by ring
      _ = (1 - c) * (x * y) := by rw [Real.mul_self_sqrt hc.le]
  rw [hmul]; constructor <;> intro h <;> nlinarith

private lemma sqrt_mul_diag_integral_eq_min {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 - c * x) * Real.sqrt (1 - c * y) *
        (min x y * (1 - max x y) / Real.sqrt ((1 - c * min x y) * (1 - c * max x y))) =
      min (x * (1 - y)) (y * (1 - x)) := by
  have hxpos := one_sub_mul_pos hc0 hc1 hx.2
  have hypos := one_sub_mul_pos hc0 hc1 hy.2
  have hne := mul_ne_zero (Real.sqrt_pos.mpr hxpos).ne' (Real.sqrt_pos.mpr hypos).ne'
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, Real.sqrt_mul hxpos.le, mul_div_cancel₀ _ hne,
      min_eq_left (by nlinarith)]
  · rw [min_eq_right hle, max_eq_left hle, Real.sqrt_mul hypos.le,
      mul_comm (Real.sqrt (1 - c * y)), mul_div_cancel₀ _ hne, min_eq_right (by nlinarith)]

private lemma sqrt_mul_involution_diag_integral_eq_min {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 - c * x) * Real.sqrt (1 - c * y) *
        (min (fkgInvolution c x) (fkgInvolution c y) *
          (1 - max (fkgInvolution c x) (fkgInvolution c y)) /
          Real.sqrt ((1 - c * min (fkgInvolution c x) (fkgInvolution c y)) *
            (1 - c * max (fkgInvolution c x) (fkgInvolution c y)))) =
      min (x * (1 - y)) (y * (1 - x)) := by
  have hanti := antitoneOn_fkgInvolution hc0 hc1
  have hmin_eq : min (fkgInvolution c x) (fkgInvolution c y) = fkgInvolution c (max x y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_right (hanti hx hy h)]
    · rw [max_eq_left h, min_eq_left (hanti hy hx h)]
  have hmax_eq : max (fkgInvolution c x) (fkgInvolution c y) = fkgInvolution c (min x y) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_left (hanti hx hy h)]
    · rw [min_eq_right h, max_eq_right (hanti hy hx h)]
  rw [hmin_eq, hmax_eq, mul_comm (1 - c * fkgInvolution c (max x y)),
    ← fkgInvolution_symm_identity hc0 hc1 ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩
      ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩]
  exact sqrt_mul_diag_integral_eq_min hc0 hc1 hx hy

private lemma sqrt_mul_cross_integral_eq_min {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 - c * x) * Real.sqrt (1 - c * y) *
        (min x (fkgInvolution c y) * (1 - max x (fkgInvolution c y)) /
          Real.sqrt ((1 - c * min x (fkgInvolution c y)) *
            (1 - c * max x (fkgInvolution c y)))) =
      min (Real.sqrt (1 - c) * (x * y)) (((1 - x) * (1 - y)) / Real.sqrt (1 - c)) := by
  let qy := fkgInvolution c y
  have hsc : Real.sqrt (1 - c) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hc1)).ne'
  have hxpos := one_sub_mul_pos hc0 hc1 hx.2
  have hypos := one_sub_mul_pos hc0 hc1 hy.2
  have hqypos := one_sub_mul_pos hc0 hc1 (fkgInvolution_mem_Icc hc0 hc1 hy).2
  have hsx : Real.sqrt (1 - c * x) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
  have hsy : Real.sqrt (1 - c * y) ≠ 0 := (Real.sqrt_pos.mpr hypos).ne'
  by_cases hle : x ≤ qy
  · rw [min_eq_left hle, max_eq_right hle,
      min_eq_left ((sqrt_mul_le_div_sqrt_iff hc0 hc1 hy).mpr hle), Real.sqrt_mul hxpos.le]
    have h4 := div_sqrt_one_sub_mul_eq_fkgInvolution hc0 hc1 hy
    change y / Real.sqrt (1 - c * y) =
      1 / Real.sqrt (1 - c) * ((1 - qy) / Real.sqrt (1 - c * qy)) at h4
    have h4' : (1 - qy) / Real.sqrt (1 - c * qy) =
        Real.sqrt (1 - c) * (y / Real.sqrt (1 - c * y)) := by field_simp [hsc] at h4 ⊢; linarith
    calc Real.sqrt (1 - c * x) * Real.sqrt (1 - c * y) *
          (x * (1 - qy) / (Real.sqrt (1 - c * x) * Real.sqrt (1 - c * qy)))
        = x * Real.sqrt (1 - c * y) * ((1 - qy) / Real.sqrt (1 - c * qy)) := by field_simp [hsx]
      _ = x * Real.sqrt (1 - c * y) * (Real.sqrt (1 - c) * (y / Real.sqrt (1 - c * y))) := by
          rw [h4']
      _ = Real.sqrt (1 - c) * (x * y) := by field_simp [hsy]
  · have hlt : qy < x := lt_of_not_ge hle
    have hmin_r : (1 - x) * (1 - y) / Real.sqrt (1 - c) ≤ Real.sqrt (1 - c) * (x * y) :=
      le_of_not_ge fun h ↦ hle ((sqrt_mul_le_div_sqrt_iff hc0 hc1 hy).mp h)
    rw [min_eq_right hlt.le, max_eq_left hlt.le, min_eq_right hmin_r, Real.sqrt_mul hqypos.le]
    have h5 := one_sub_div_sqrt_eq_fkgInvolution hc0 hc1 hy
    change 1 / Real.sqrt (1 - c) * ((1 - y) / Real.sqrt (1 - c * y)) =
      qy / Real.sqrt (1 - c * qy) at h5
    calc Real.sqrt (1 - c * x) * Real.sqrt (1 - c * y) *
          (qy * (1 - x) / (Real.sqrt (1 - c * qy) * Real.sqrt (1 - c * x)))
        = (1 - x) * Real.sqrt (1 - c * y) * (qy / Real.sqrt (1 - c * qy)) := by field_simp [hsx]
      _ = (1 - x) * Real.sqrt (1 - c * y) *
            (1 / Real.sqrt (1 - c) * ((1 - y) / Real.sqrt (1 - c * y))) := by rw [← h5]
      _ = (1 - x) * (1 - y) / Real.sqrt (1 - c) := by field_simp [hsy, hsc]

/-- For arbitrary Borel measures $\alpha, \beta$ on $[0, 1]$ and any $c \in [0, 1)$,
$$K_c(\alpha, \beta)^2 \le K_0(\alpha, \alpha^{\mathsf{R}}) \, K_0(\beta, \beta^{\mathsf{R}}).$$ -/
theorem fkgKernel_sq_le (α β : Measure unitInterval) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    fkgKernel c α β ^ 2 ≤
      fkgKernel 0 α (reverseUnitMeasure α) * fkgKernel 0 β (reverseUnitMeasure β) := by
  by_cases hα0 : fkgKernel 0 α (reverseUnitMeasure α) = 0
  · rw [hα0, zero_mul, fkgKernel_restrict_openUnitSet c α β,
      restrict_openUnitSet_eq_zero_of_fkgKernel_eq_zero hα0]; simp [fkgKernel]
  by_cases hβ0 : fkgKernel 0 β (reverseUnitMeasure β) = 0
  · rw [hβ0, mul_zero, fkgKernel_restrict_openUnitSet c α β,
      restrict_openUnitSet_eq_zero_of_fkgKernel_eq_zero hβ0]; simp [fkgKernel]
  by_cases hα_top : fkgKernel 0 α (reverseUnitMeasure α) = ⊤
  · rw [hα_top, ENNReal.top_mul hβ0]; exact le_top
  by_cases hβ_top : fkgKernel 0 β (reverseUnitMeasure β) = ⊤
  · rw [hβ_top, ENNReal.mul_top hα0]; exact le_top
  let α' : Measure unitInterval := α.restrict openUnitSet
  let β' : Measure unitInterval := β.restrict openUnitSet
  have : SigmaFinite α' :=
    sigmaFinite_restrict_openUnitSet_of_fkgKernel_lt_top (lt_top_iff_ne_top.mpr hα_top)
  have : SigmaFinite β' :=
    sigmaFinite_restrict_openUnitSet_of_fkgKernel_lt_top (lt_top_iff_ne_top.mpr hβ_top)
  let q_unit : unitInterval → ℝ := fun y ↦ fkgInvolution c (y : ℝ)
  have hq_meas : Measurable q_unit := by
    change Measurable fun y : unitInterval ↦ (1 - (y : ℝ)) / (1 - c * (y : ℝ)); fun_prop
  have hq_mem : ∀ y : unitInterval, q_unit y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y ↦ fkgInvolution_mem_Icc hc0 hc1 y.2
  let A : ℝ × ℝ → ℝ≥0∞ := fkgIntervalMass c α' Subtype.val
  let B : ℝ × ℝ → ℝ≥0∞ := fkgIntervalMass c β' q_unit
  have hA_meas : Measurable A := measurable_fkgIntervalMass c α' measurable_subtype_coe
  have hB_meas : Measurable B := measurable_fkgIntervalMass c β' hq_meas
  have hw_meas : Measurable (fkgTriangleWeight c) := measurable_fkgTriangleWeight hc0 hc1
  have hKα : fkgKernel 0 α (reverseUnitMeasure α) =
      ∫⁻ p : ℝ × ℝ, fkgTriangleWeight c p * (A p * A p) ∂(volume.prod volume) := by
    rw [fkgKernel_zero_reverse_eq_restrict_openUnitSet,
      lintegral_fkgTriangleWeight_mul_intervalMass hc0 hc1 α' α'
        measurable_subtype_coe measurable_subtype_coe (fun x ↦ x.2) (fun y ↦ y.2)]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
      rw [sqrt_mul_diag_integral_eq_min hc0 hc1 x.2 y.2]
  have hKβ : fkgKernel 0 β (reverseUnitMeasure β) =
      ∫⁻ p : ℝ × ℝ, fkgTriangleWeight c p * (B p * B p) ∂(volume.prod volume) := by
    rw [fkgKernel_zero_reverse_eq_restrict_openUnitSet,
      lintegral_fkgTriangleWeight_mul_intervalMass hc0 hc1 β' β' hq_meas hq_meas hq_mem hq_mem]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
      rw [sqrt_mul_involution_diag_integral_eq_min hc0 hc1 x.2 y.2]
  have hKc : fkgKernel c α β =
      ∫⁻ p : ℝ × ℝ, fkgTriangleWeight c p * (A p * B p) ∂(volume.prod volume) := by
    rw [fkgKernel_restrict_openUnitSet c α β, fkgKernel_def,
      lintegral_fkgTriangleWeight_mul_intervalMass hc0 hc1 α' β'
        measurable_subtype_coe hq_meas (fun x ↦ x.2) hq_mem]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
      rw [sqrt_mul_cross_integral_eq_min hc0 hc1 x.2 y.2]
  rw [hKc, hKα, hKβ]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ fkgTriangleWeight c p * (A p * A p)
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ fkgTriangleWeight c p * (B p * B p)
  have hrpow_half : ∀ z : ℝ≥0∞, z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := fun z ↦ by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by positivity) (by positivity)]
    norm_num
  have hpt : ∀ p : ℝ × ℝ,
      fkgTriangleWeight c p * (A p * B p) = F p ^ (1 / 2 : ℝ) * G p ^ (1 / 2 : ℝ) := fun p ↦ by
    dsimp only [F, G]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2),
      hrpow_half, hrpow_half]
    calc fkgTriangleWeight c p * (A p * B p)
        = (fkgTriangleWeight c p ^ (1 / 2 : ℝ) * fkgTriangleWeight c p ^ (1 / 2 : ℝ)) *
            (A p * B p) := by rw [hrpow_half]
      _ = fkgTriangleWeight c p ^ (1 / 2 : ℝ) * A p *
            (fkgTriangleWeight c p ^ (1 / 2 : ℝ) * B p) := by ring
  simp_rw [hpt]
  have hcs := ENNReal.lintegral_mul_norm_pow_le (μ := volume.prod volume)
    (hw_meas.mul (hA_meas.mul hA_meas)).aemeasurable
    (hw_meas.mul (hB_meas.mul hB_meas)).aemeasurable
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpow2 : ∀ z : ℝ≥0∞, (z ^ (1 / 2 : ℝ)) ^ 2 = z := fun z ↦ by rw [sq, hrpow_half]
  change (∫⁻ p : ℝ × ℝ, F p ^ (1 / 2 : ℝ) * G p ^ (1 / 2 : ℝ) ∂(volume.prod volume)) ^ 2 ≤
    (∫⁻ p : ℝ × ℝ, F p ∂(volume.prod volume)) * (∫⁻ p : ℝ × ℝ, G p ∂(volume.prod volume))
  exact (pow_le_pow_left' hcs 2).trans_eq (by rw [mul_pow, hpow2, hpow2]; rfl)


end Papers.arxiv_2505_02685
