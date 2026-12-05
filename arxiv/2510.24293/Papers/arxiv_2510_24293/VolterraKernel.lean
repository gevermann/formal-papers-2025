module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean Hawkes Kernels, Iterated Convolutions, and Subcritical Resolvents

Causal mark-integrated mean kernels, mark-space $L^1$ norms, Tonelli–Fubini and
Jensen/Cauchy–Schwarz identities, iterated causal half-line convolutions, and basic subcritical
resolvent properties for marked Hawkes processes (`arXiv:2510.24293v1`).

## Main declarations

- **Mean Hawkes kernel and mark $L^1$ norm**:
  `hawkesMeanKernel`, `measurable_hawkesMeanKernel`, `hawkesMeanKernel_nonneg`,
  `integrable_hawkesSlice_of_bdd`, `hawkesMeanKernel_le_of_bdd`, `hawkesMarkL1Norm`,
  `measurable_hawkesMarkL1Norm`, `hawkesMarkL1Norm_nonneg`, `integrable_hawkesMarkL1Norm`,
  `sq_integral_hawkesMarkL1Norm_le`, `ae_integrableOn_and_integrable_sq_hawkesMarkL1Norm_iff`,
  `integrableOn_hawkesMeanKernel_Ici`,
  `integral_hawkesMarkL1Norm_eq_setIntegral_Ici_hawkesMeanKernel`,
  `sq_setIntegral_Ici_hawkesMeanKernel_le`.
- **Iterated convolutions and Hawkes resolvent**:
  `hawkesKernelIter`, `hawkesKernelIter_eq_zero_of_neg`, `hawkesKernelIter_nonneg`,
  `measurable_hawkesKernelIter`, `integrableOn_hawkesKernelIter_Ici`,
  `setIntegral_Ici_hawkesKernelIter`, `hawkesKernelIter_le_of_bdd`, `hawkesResolvent`,
  `hawkesNegResolvent`, `integrableOn_hawkesResolvent_Ici`, `setIntegral_Ici_hawkesResolvent`,
  `one_add_setIntegral_Ici_hawkesResolvent`, `integrableOn_mul_id_hawkesResolvent_Ici`,
  `setIntegral_Ici_mul_id_hawkesResolvent_eq`, `setIntegral_Ici_mul_id_hawkesResolvent_le`.

## Source correspondence

`arXiv:2510.24293v1`:
- Section 2.1 equation `(2.4)`: mark-space square-integrability of
  $x \mapsto \|f(\cdot, x)\|_{L^1([0, \infty))}$.
- Section 3: mean kernel `(3.1)`, stability `(3.2)`, iterated convolution norms `(3.6)`,
  resolvent $L^1$ norm
  `(3.8)`, and first-moment bound `(3.17)`.
- Section 4.2 Remark 4.5: Tonelli identity
  $\mathbb{E}[H(X_1)] = \|F\|_{L^1}$ and $1 + \|R\|_{L^1} = (1 - \|F\|_{L^1})^{-1}$.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_24293

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Mean Hawkes Kernel and Mark-Space $L^1$ Norm -/

section MeanKernel

/-- Causal mark-averaged Hawkes excitation kernel:
$F(t) = 0$ for $t < 0$ and $F(t) = \int_{\mathcal{X}} f(t, x)\,dQ(x)$ for $t \ge 0$. -/
def hawkesMeanKernel {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ)
    (t : ℝ) : ℝ :=
  if t < 0 then 0 else ∫ x, f (t, x) ∂Q

/-- Definitional unfolding of `hawkesMeanKernel`. -/
theorem hawkesMeanKernel_def {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ) :
    hawkesMeanKernel Q f = fun t ↦ if t < 0 then 0 else ∫ x, f (t, x) ∂Q := by rfl

@[simp, grind =] theorem hawkesMeanKernel_of_neg {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ) {t : ℝ} (ht : t < 0) :
    hawkesMeanKernel Q f t = 0 := by
  rw [hawkesMeanKernel_def]; simp [ht]

@[simp, grind =] theorem hawkesMeanKernel_of_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hawkesMeanKernel Q f t = ∫ x, f (t, x) ∂Q := by
  rw [hawkesMeanKernel_def]; simp [not_lt.mpr ht]

/-- For an s-finite mark measure $Q$ and jointly measurable $f$, `hawkesMeanKernel Q f` is
measurable on $\mathbb{R}$. -/
theorem measurable_hawkesMeanKernel {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} [SFinite Q]
    {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) :
    Measurable (hawkesMeanKernel Q f) := by
  rw [hawkesMeanKernel_def]
  exact Measurable.ite measurableSet_Iio measurable_const
    hf.stronglyMeasurable.integral_prod_right'.measurable

/-- Pointwise nonnegativity of `hawkesMeanKernel` for a nonnegative excitation kernel $f$. -/
theorem hawkesMeanKernel_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    {f : ℝ × 𝒳 → ℝ} (hf₀ : ∀ t x, 0 ≤ f (t, x)) (t : ℝ) :
    0 ≤ hawkesMeanKernel Q f t := by
  by_cases ht : t < 0
  · simp [ht]
  · rw [hawkesMeanKernel_of_nonneg Q f (not_lt.mp ht)]
    exact integral_nonneg fun x ↦ hf₀ t x

/-- For a finite mark measure $Q$ and bounded nonnegative measurable $f$, every time slice
$x \mapsto f(t, x)$ is $Q$-integrable. -/
theorem integrable_hawkesSlice_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳}
    [IsFiniteMeasure Q] {f : ℝ × 𝒳 → ℝ} {B : ℝ} (hf : Measurable f)
    (hf₀ : ∀ t x, 0 ≤ f (t, x)) (hB : ∀ t x, f (t, x) ≤ B) (t : ℝ) :
    Integrable (fun x ↦ f (t, x)) Q :=
  (integrable_const (max B 0)).mono'
    (by fun_prop : Measurable fun x ↦ f (t, x)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ t x)]
      exact (hB t x).trans (le_max_left B 0))

/-- Uniform upper bound on `hawkesMeanKernel Q f` under a probability measure $Q$ when $f \le B$
with $B \ge 0$. -/
theorem hawkesMeanKernel_le_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳}
    [IsProbabilityMeasure Q] {f : ℝ × 𝒳 → ℝ} {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ t x, f (t, x) ≤ B) (t : ℝ) :
    hawkesMeanKernel Q f t ≤ B := by
  by_cases ht : t < 0
  · simp [ht, hB₀]
  · rw [hawkesMeanKernel_of_nonneg Q f (not_lt.mp ht)]
    by_cases hi : Integrable (fun x ↦ f (t, x)) Q
    · refine (integral_mono hi (integrable_const B) (fun x ↦ hB t x)).trans_eq ?_
      simp
    · rw [integral_undef hi]
      exact hB₀

/-- Mark-dependent half-line $L^1$ excitation integral
$H(x) = \int_{[0, \infty)} f(t, x)\,dt$. -/
def hawkesMarkL1Norm {𝒳 : Type*} (f : ℝ × 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∫ t in Ici 0, f (t, x)

/-- Definitional unfolding of `hawkesMarkL1Norm`. -/
theorem hawkesMarkL1Norm_def {𝒳 : Type*} (f : ℝ × 𝒳 → ℝ) :
    hawkesMarkL1Norm f = fun x ↦ ∫ t in Ici 0, f (t, x) := by rfl

@[simp, grind =] theorem hawkesMarkL1Norm_apply {𝒳 : Type*} (f : ℝ × 𝒳 → ℝ) (x : 𝒳) :
    hawkesMarkL1Norm f x = ∫ t in Ici 0, f (t, x) := by rfl

/-- Joint measurability of $f$ implies measurability of `hawkesMarkL1Norm f`. -/
theorem measurable_hawkesMarkL1Norm {𝒳 : Type*} [MeasurableSpace 𝒳] {f : ℝ × 𝒳 → ℝ}
    (hf : Measurable f) :
    Measurable (hawkesMarkL1Norm f) := by
  rw [hawkesMarkL1Norm_def]
  exact hf.stronglyMeasurable.integral_prod_left'.measurable

/-- Pointwise nonnegativity of `hawkesMarkL1Norm` for a nonnegative excitation kernel $f$. -/
theorem hawkesMarkL1Norm_nonneg {𝒳 : Type*} {f : ℝ × 𝒳 → ℝ} (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (x : 𝒳) :
    0 ≤ hawkesMarkL1Norm f x := by
  rw [hawkesMarkL1Norm_apply]
  exact setIntegral_nonneg measurableSet_Ici fun t _ ↦ hf₀ t x

/-- Under a probability measure $Q$, square-integrability of `hawkesMarkL1Norm f` implies
integrability of `hawkesMarkL1Norm f`. -/
theorem integrable_hawkesMarkL1Norm {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳}
    [IsProbabilityMeasure Q] {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    (hL2 : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q) :
    Integrable (hawkesMarkL1Norm f) Q :=
  ((integrable_const (1 : ℝ)).add hL2).mono' (measurable_hawkesMarkL1Norm hf).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rcases abs_cases (hawkesMarkL1Norm f x) with ⟨h, _⟩ | ⟨h, _⟩
      · nlinarith [sq_nonneg (hawkesMarkL1Norm f x - 1), h]
      · nlinarith [sq_nonneg (hawkesMarkL1Norm f x + 1), h])

/-- Jensen / Cauchy–Schwarz inequality for `hawkesMarkL1Norm f` under a probability measure $Q$:
$(\int_{\mathcal{X}} H(x)\,dQ(x))^2 \le \int_{\mathcal{X}} H(x)^2\,dQ(x)$. -/
theorem sq_integral_hawkesMarkL1Norm_le {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳}
    [IsProbabilityMeasure Q] {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    (hL2 : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q) :
    (∫ x, hawkesMarkL1Norm f x ∂Q) ^ 2 ≤ ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q := by
  have hL1 : Integrable (hawkesMarkL1Norm f) Q := integrable_hawkesMarkL1Norm hf hL2
  set μH : ℝ := ∫ x, hawkesMarkL1Norm f x ∂Q
  have hdiff_i : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2 -
      (2 * μH) * hawkesMarkL1Norm f x) Q := hL2.sub (hL1.const_mul (2 * μH))
  have hsq_eq : (fun x ↦ (hawkesMarkL1Norm f x - μH) ^ 2) =
      fun x ↦ ((hawkesMarkL1Norm f x) ^ 2 - (2 * μH) * hawkesMarkL1Norm f x) + μH ^ 2 :=
    funext fun x ↦ by ring
  have hnn : 0 ≤ ∫ x, (hawkesMarkL1Norm f x - μH) ^ 2 ∂Q :=
    integral_nonneg fun x ↦ sq_nonneg _
  rw [hsq_eq, integral_add hdiff_i (integrable_const (μH ^ 2)),
    integral_sub hL2 (hL1.const_mul (2 * μH)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  nlinarith

/-- Equivalence between the extended-real second-moment condition
$\int_{\mathcal{X}}^- (\int_{[0, \infty)}^- f(t, x)\,dt)^2\,dQ(x) < \infty$ and almost-everywhere
fiber integrability paired with Bochner square-integrability of `hawkesMarkL1Norm f`. -/
theorem ae_integrableOn_and_integrable_sq_hawkesMarkL1Norm_iff {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Q : Measure 𝒳} {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x)) :
    ((∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0)) ∧
        Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q) ↔
      ∫⁻ x, (∫⁻ t in Ici 0, ENNReal.ofReal (f (t, x))) ^ 2 ∂Q ≠ ⊤ := by
  let L : 𝒳 → ℝ≥0∞ := fun x ↦ ∫⁻ t in Ici 0, ENNReal.ofReal (f (t, x))
  have hL_m : Measurable L := (ENNReal.measurable_ofReal.comp hf).lintegral_prod_left'
  constructor
  · rintro ⟨hf_int, hL2⟩
    have hae_eq : ∀ᵐ x ∂Q, L x ^ 2 = ENNReal.ofReal ((hawkesMarkL1Norm f x) ^ 2) := by
      filter_upwards [hf_int] with x hx
      have h1 : L x = ENNReal.ofReal (hawkesMarkL1Norm f x) := by
        rw [hawkesMarkL1Norm_apply, ofReal_integral_eq_lintegral_ofReal hx
          (Eventually.of_forall fun t ↦ hf₀ t x)]
      rw [h1, ← ENNReal.ofReal_pow (hawkesMarkL1Norm_nonneg hf₀ x)]
    rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hL2
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  · intro hfin
    have hae_lt : ∀ᵐ x ∂Q, L x ^ 2 < ⊤ := ae_lt_top (hL_m.pow_const 2) hfin
    have hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0) := by
      filter_upwards [hae_lt] with x hx
      refine ⟨(by fun_prop : Measurable fun t ↦ f (t, x)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (hf₀ t x)]
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      exact hx.ne (by dsimp only [L]; rw [hge]; simp)
    refine ⟨hf_int, ((measurable_hawkesMarkL1Norm hf).pow_const 2).aestronglyMeasurable, ?_⟩
    have hae_norm : ∀ᵐ x ∂Q, ‖(hawkesMarkL1Norm f x) ^ 2‖ₑ = L x ^ 2 := by
      filter_upwards [hf_int] with x hx
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (hawkesMarkL1Norm_nonneg hf₀ x),
        hawkesMarkL1Norm_apply, ofReal_integral_eq_lintegral_ofReal hx
          (Eventually.of_forall fun t ↦ hf₀ t x)]
    rw [HasFiniteIntegral, lintegral_congr_ae hae_norm]
    exact lt_top_iff_ne_top.mpr hfin

section TonelliFubini

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} [IsProbabilityMeasure Q]
  {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
  (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
  (hL2 : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
include hf hf₀ hf_int hL2

private lemma integrable_prod_hawkesKernel :
    Integrable f ((volume.restrict (Ici (0 : ℝ))).prod Q) := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hL1 : Integrable (hawkesMarkL1Norm f) Q := integrable_hawkesMarkL1Norm hf hL2
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hf.eNorm.aemeasurable]
  have hae : ∀ᵐ x ∂Q, (∫⁻ t, ‖f (t, x)‖ₑ ∂μ) = ENNReal.ofReal (hawkesMarkL1Norm f x) := by
    filter_upwards [hf_int] with x hx
    rw [hawkesMarkL1Norm_apply, ofReal_integral_eq_lintegral_ofReal hx
      (Eventually.of_forall fun t ↦ hf₀ t x)]
    exact lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (hf₀ t x)
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hL1
    (Eventually.of_forall fun x ↦ hawkesMarkL1Norm_nonneg hf₀ x)]
  exact ENNReal.ofReal_lt_top

/-- Under a probability measure $Q$, almost-everywhere fiber integrability and square-integrability
of `hawkesMarkL1Norm f` imply that `hawkesMeanKernel Q f` lies in $L^1([0, \infty))$. -/
theorem integrableOn_hawkesMeanKernel_Ici : IntegrableOn (hawkesMeanKernel Q f) (Ici 0) :=
  IntegrableOn.congr_fun (integrable_prod_hawkesKernel hf hf₀ hf_int hL2).integral_prod_left
    (fun _ ht ↦ (hawkesMeanKernel_of_nonneg Q f ht).symm) measurableSet_Ici

/-- Tonelli–Fubini identity equating the mark expectation of `hawkesMarkL1Norm f` and the
half-line $L^1$ integral of `hawkesMeanKernel Q f`. -/
theorem integral_hawkesMarkL1Norm_eq_setIntegral_Ici_hawkesMeanKernel :
    ∫ x, hawkesMarkL1Norm f x ∂Q = ∫ t in Ici 0, hawkesMeanKernel Q f t := by
  have hprod := integrable_prod_hawkesKernel hf hf₀ hf_int hL2
  calc
    ∫ x, hawkesMarkL1Norm f x ∂Q
        = ∫ x, (∫ t in Ici 0, f (t, x)) ∂Q := by simp [hawkesMarkL1Norm_apply]
    _ = ∫ t in Ici 0, ∫ x, f (t, x) ∂Q :=
        (integral_integral_swap (f := fun t x ↦ f (t, x)) hprod).symm
    _ = ∫ t in Ici 0, hawkesMeanKernel Q f t :=
        setIntegral_congr_fun measurableSet_Ici fun _ ht ↦ (hawkesMeanKernel_of_nonneg Q f ht).symm

/-- Jensen / Cauchy–Schwarz bound comparing the squared $L^1([0, \infty))$ norm of
`hawkesMeanKernel Q f` against the mark-space second moment of `hawkesMarkL1Norm f`. -/
theorem sq_setIntegral_Ici_hawkesMeanKernel_le :
    (∫ t in Ici 0, hawkesMeanKernel Q f t) ^ 2 ≤ ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q := by
  rw [← integral_hawkesMarkL1Norm_eq_setIntegral_Ici_hawkesMeanKernel hf hf₀ hf_int hL2]
  exact sq_integral_hawkesMarkL1Norm_le hf hL2

end TonelliFubini

end MeanKernel

/-! ### 2. Iterated Convolutions and Basic Hawkes Resolvent API -/

section HawkesResolvent

/-- Real iterated causal half-line convolution powers $F_{n + 1} = F_n * F$ with $F_1 = F$. -/
def hawkesKernelIter (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => F t
  | n + 1, t => halfLineConv (hawkesKernelIter F n) F t

/-- Definitional unfolding of `hawkesKernelIter`. -/
theorem hawkesKernelIter_def (F : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    hawkesKernelIter F n t = match n with
      | 0 => F t
      | n + 1 => halfLineConv (hawkesKernelIter F n) F t := by
  cases n <;> rfl

@[simp, grind =] theorem hawkesKernelIter_zero (F : ℝ → ℝ) (t : ℝ) :
    hawkesKernelIter F 0 t = F t := by rfl

@[simp, grind =] theorem hawkesKernelIter_succ (F : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    hawkesKernelIter F (n + 1) t = halfLineConv (hawkesKernelIter F n) F t := by rfl

/-- If $F$ vanishes on $(-\infty, 0)$, every iterated causal convolution `hawkesKernelIter F n`
vanishes on $(-\infty, 0)$. -/
theorem hawkesKernelIter_eq_zero_of_neg {F : ℝ → ℝ} (hFneg : ∀ t < 0, F t = 0) :
    ∀ (n : ℕ) {t : ℝ}, t < 0 → hawkesKernelIter F n t = 0
  | 0, _, ht => hFneg _ ht
  | _ + 1, _, ht => halfLineConv_eq_zero_of_nonpos ht.le

/-- Nonnegativity on $[0, \infty)$ is preserved by all iterated convolutions `hawkesKernelIter`. -/
theorem hawkesKernelIter_nonneg {F : ℝ → ℝ} (hF₀ : ∀ t ≥ 0, 0 ≤ F t) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ hawkesKernelIter F n t
  | 0, _, ht => hF₀ _ ht
  | n + 1, t, _ => halfLineConv_nonneg (fun _ hs ↦ hawkesKernelIter_nonneg hF₀ n hs) hF₀ t

/-- Measurability is preserved by all iterated convolutions `hawkesKernelIter`. -/
theorem measurable_hawkesKernelIter {F : ℝ → ℝ} (hF : Measurable F) :
    ∀ n : ℕ, Measurable (hawkesKernelIter F n)
  | 0 => hF
  | n + 1 => measurable_halfLineConv (measurable_hawkesKernelIter hF n) hF

/-- $L^1([0, \infty))$ integrability is preserved by all iterated convolutions `hawkesKernelIter`
for nonnegative measurable kernels. -/
theorem integrableOn_hawkesKernelIter_Ici {F : ℝ → ℝ} (hF : Measurable F)
    (hF₀ : ∀ t ≥ 0, 0 ≤ F t) (hFi : IntegrableOn F (Ici 0)) :
    ∀ n : ℕ, IntegrableOn (hawkesKernelIter F n) (Ici 0)
  | 0 => hFi
  | n + 1 => integrableOn_halfLineConv_Ici (measurable_hawkesKernelIter hF n) hF
      (fun _ hs ↦ hawkesKernelIter_nonneg hF₀ n hs) hF₀
      (integrableOn_hawkesKernelIter_Ici hF hF₀ hFi n) hFi

/-- Exact $L^1([0, \infty))$ power identity $\|F_{n+1}\|_{L^1} = \|F\|_{L^1}^{n+1}$ for iterated
half-line convolutions of a nonnegative integrable kernel. -/
theorem setIntegral_Ici_hawkesKernelIter {F : ℝ → ℝ} (hF : Measurable F)
    (hF₀ : ∀ t ≥ 0, 0 ≤ F t) (hFi : IntegrableOn F (Ici 0)) :
    ∀ n : ℕ, ∫ t in Ici 0, hawkesKernelIter F n t = (∫ t in Ici 0, F t) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      simp_rw [hawkesKernelIter_succ]
      rw [setIntegral_Ici_halfLineConv (measurable_hawkesKernelIter hF n) hF
        (fun _ hs ↦ hawkesKernelIter_nonneg hF₀ n hs) hF₀
        (integrableOn_hawkesKernelIter_Ici hF hF₀ hFi n) hFi,
        setIntegral_Ici_hawkesKernelIter hF hF₀ hFi n, ← pow_succ]

/-- Global uniform geometric bound on $[0, \infty)$ for iterated convolutions of a bounded
nonnegative $L^1([0, \infty))$ kernel: $F_{n + 1}(t) \le B\,\|F\|_{L^1}^n$ for all $t \ge 0$. -/
theorem hawkesKernelIter_le_of_bdd {F : ℝ → ℝ} {B : ℝ} (hF : Measurable F)
    (hF₀ : ∀ t ≥ 0, 0 ≤ F t) (hFi : IntegrableOn F (Ici 0)) (hFB : ∀ t ≥ 0, F t ≤ B) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → hawkesKernelIter F n t ≤ B * (∫ s in Ici 0, F s) ^ n
  | 0, t, ht => by simpa using hFB t ht
  | n + 1, t, _ => by
      have hB₀ : 0 ≤ B := (hF₀ 0 le_rfl).trans (hFB 0 le_rfl)
      have hFn_i : IntegrableOn (hawkesKernelIter F n) (Ici 0) :=
        integrableOn_hawkesKernelIter_Ici hF hF₀ hFi n
      have hprod_i : IntegrableOn (fun s ↦ hawkesKernelIter F n s * F (t - s)) (Icc 0 t) :=
        (hFn_i.mono_set Icc_subset_Ici_self).mul_bdd
          (hF.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ (t - s) (sub_nonneg.mpr hs.2))]
            exact hFB (t - s) (sub_nonneg.mpr hs.2))
      rw [hawkesKernelIter_succ, halfLineConv_apply]
      calc
        ∫ s in Icc 0 t, hawkesKernelIter F n s * F (t - s)
            ≤ ∫ s in Icc 0 t, hawkesKernelIter F n s * B :=
              setIntegral_mono_on hprod_i
                ((hFn_i.mono_set Icc_subset_Ici_self).mul_const B) measurableSet_Icc
                fun s hs ↦ mul_le_mul_of_nonneg_left (hFB (t - s) (sub_nonneg.mpr hs.2))
                  (hawkesKernelIter_nonneg hF₀ n hs.1)
        _ ≤ ∫ s in Ici 0, hawkesKernelIter F n s * B :=
              setIntegral_mono_set (hFn_i.mul_const B)
                (ae_restrict_of_forall_mem measurableSet_Ici fun _ hs ↦
                  mul_nonneg (hawkesKernelIter_nonneg hF₀ n hs) hB₀)
                (Eventually.of_forall Icc_subset_Ici_self)
        _ = B * (∫ s in Ici 0, F s) ^ (n + 1) := by
              rw [integral_mul_const, setIntegral_Ici_hawkesKernelIter hF hF₀ hFi n, mul_comm]

/-- Positive Volterra resolvent $R(t)$ associated with the marked Hawkes kernel $(Q, f)$, defined
as `halfLineResolvent (hawkesMeanKernel Q f)`. -/
def hawkesResolvent {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ) : ℝ → ℝ :=
  halfLineResolvent (hawkesMeanKernel Q f)

/-- Definitional unfolding of `hawkesResolvent`. -/
theorem hawkesResolvent_def {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ) :
    hawkesResolvent Q f = halfLineResolvent (hawkesMeanKernel Q f) := by rfl

/-- Pointwise bridge expressing `hawkesResolvent Q f t` as
`halfLineResolvent (hawkesMeanKernel Q f) t`. -/
theorem hawkesResolvent_eq_halfLineResolvent {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    (f : ℝ × 𝒳 → ℝ) (t : ℝ) :
    hawkesResolvent Q f t = halfLineResolvent (hawkesMeanKernel Q f) t := by rfl

/-- Pointwise nonnegativity of `hawkesResolvent` on $\mathbb{R}$. -/
theorem hawkesResolvent_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    (f : ℝ × 𝒳 → ℝ) (t : ℝ) :
    0 ≤ hawkesResolvent Q f t := by
  rw [hawkesResolvent_eq_halfLineResolvent]
  exact halfLineResolvent_nonneg (hawkesMeanKernel Q f) t

@[simp, grind =] theorem hawkesResolvent_of_neg {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ) {t : ℝ} (ht : t < 0) :
    hawkesResolvent Q f t = 0 := by
  rw [hawkesResolvent_eq_halfLineResolvent]
  exact halfLineResolvent_eq_zero_of_neg (hawkesMeanKernel Q f) ht

/-- Measurability of `hawkesResolvent Q f` for an s-finite measure $Q$ and measurable $f$. -/
theorem measurable_hawkesResolvent {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} [SFinite Q]
    {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) :
    Measurable (hawkesResolvent Q f) := by
  rw [hawkesResolvent_def]
  exact measurable_halfLineResolvent (measurable_hawkesMeanKernel hf)

/-- Signed Gripenberg resolvent $r(t) = -R(t)$ of $-F$ for the marked Hawkes kernel $(Q, f)$. -/
def hawkesNegResolvent {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ)
    (t : ℝ) : ℝ :=
  -hawkesResolvent Q f t

/-- Definitional unfolding of `hawkesNegResolvent`. -/
theorem hawkesNegResolvent_def {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    (f : ℝ × 𝒳 → ℝ) :
    hawkesNegResolvent Q f = fun t ↦ -hawkesResolvent Q f t := by rfl

@[simp, grind =] theorem hawkesNegResolvent_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Q : Measure 𝒳) (f : ℝ × 𝒳 → ℝ) (t : ℝ) :
    hawkesNegResolvent Q f t = -hawkesResolvent Q f t := by rfl

section SubcriticalHawkesSFinite

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} [SFinite Q] {f : ℝ × 𝒳 → ℝ}
  (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
  (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
  (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
include hf hf₀ hFi hFlt

/-- Subcritical $L^1([0, \infty))$ integrability of `hawkesResolvent Q f`. -/
theorem integrableOn_hawkesResolvent_Ici : IntegrableOn (hawkesResolvent Q f) (Ici 0) := by
  rw [hawkesResolvent_def]
  exact integrableOn_halfLineResolvent_Ici (measurable_hawkesMeanKernel hf)
    (fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t) hFi hFlt

/-- Exact $L^1([0, \infty))$ norm identity $\|R\|_{L^1} = \|F\|_{L^1} / (1 - \|F\|_{L^1})$ for
`hawkesResolvent Q f` in the subcritical regime. -/
theorem setIntegral_Ici_hawkesResolvent :
    ∫ t in Ici 0, hawkesResolvent Q f t =
      (∫ t in Ici 0, hawkesMeanKernel Q f t) / (1 - ∫ t in Ici 0, hawkesMeanKernel Q f t) := by
  rw [hawkesResolvent_def]
  exact setIntegral_Ici_halfLineResolvent (measurable_hawkesMeanKernel hf)
    (fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t) hFi hFlt

/-- Subcritical branching multiplier identity $1 + \|R\|_{L^1} = (1 - \|F\|_{L^1})^{-1}$. -/
theorem one_add_setIntegral_Ici_hawkesResolvent :
    1 + ∫ t in Ici 0, hawkesResolvent Q f t =
      1 / (1 - ∫ t in Ici 0, hawkesMeanKernel Q f t) := by
  rw [setIntegral_Ici_hawkesResolvent hf hf₀ hFi hFlt]
  have hne : 1 - ∫ t in Ici 0, hawkesMeanKernel Q f t ≠ 0 := (sub_pos.mpr hFlt).ne'
  field_simp [hne]
  ring

/-- First-moment integrability of `hawkesResolvent Q f` on $[0, \infty)$ when
$t \mapsto t\,F(t)$ is integrable on $[0, \infty)$. -/
theorem integrableOn_mul_id_hawkesResolvent_Ici
    (hFm : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0)) :
    IntegrableOn (fun t ↦ t * hawkesResolvent Q f t) (Ici 0) :=
  integrableOn_mul_id_Ici_of_resolvent (measurable_hawkesMeanKernel hf)
    (fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t) hFi hFlt hFm
    (measurable_hawkesResolvent hf) (fun t _ ↦ hawkesResolvent_nonneg Q f t)
    (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt)
    (by rw [hawkesResolvent_def]
        exact ae_halfLineResolvent_eq (measurable_hawkesMeanKernel hf)
          (fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t) hFi hFlt)

/-- Exact first-moment identity
$\int_0^\infty t\,R(t)\,dt = (\int_0^\infty t\,F(t)\,dt) / (1 - \|F\|_{L^1})^2$. -/
theorem setIntegral_Ici_mul_id_hawkesResolvent_eq
    (hFm : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0)) :
    ∫ t in Ici 0, t * hawkesResolvent Q f t =
      (∫ t in Ici 0, t * hawkesMeanKernel Q f t) /
        (1 - ∫ t in Ici 0, hawkesMeanKernel Q f t) ^ 2 := by
  rw [setIntegral_Ici_mul_id_eq_of_resolvent (measurable_hawkesMeanKernel hf)
    (fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t) hFi hFlt hFm
    (measurable_hawkesResolvent hf) (fun t _ ↦ hawkesResolvent_nonneg Q f t)
    (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt)
    (by rw [hawkesResolvent_def]
        exact ae_halfLineResolvent_eq (measurable_hawkesMeanKernel hf)
          (fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t) hFi hFlt)]
  ring

/-- First-moment upper bound
$\int_0^\infty t\,R(t)\,dt \le (\int_0^\infty t\,F(t)\,dt) / (1 - \|F\|_{L^1})^2$. -/
theorem setIntegral_Ici_mul_id_hawkesResolvent_le
    (hFm : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0)) :
    ∫ t in Ici 0, t * hawkesResolvent Q f t ≤
      (∫ t in Ici 0, t * hawkesMeanKernel Q f t) /
        (1 - ∫ t in Ici 0, hawkesMeanKernel Q f t) ^ 2 :=
  (setIntegral_Ici_mul_id_hawkesResolvent_eq hf hf₀ hFi hFlt hFm).le

end SubcriticalHawkesSFinite

end HawkesResolvent

end Papers.arxiv_2510_24293
