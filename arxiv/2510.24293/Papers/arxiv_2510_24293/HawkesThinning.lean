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

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2510_24293.MarkedPointProcess
public import Papers.arxiv_2510_24293.VolterraKernel

/-!
# Marked Hawkes Kernels and Picard Thinning Fixed-Point Construction

Formalizes the causal marked Hawkes intensity $\lambda(t)$ and kernel $\kappa(t, A)$, the
monotone Picard thinning fixed-point construction on Poisson configuration space
$\mathrm{Measure}(\mathbb{R} \times (\mathcal{X} \times \mathbb{R}))$, and uniqueness of
locally finite integer-valued fixed points (`arXiv:2510.24293v1`, Sections 2.1 and 2.3).

## Main declarations

- **Causal Hawkes intensity and kernel**:
  `hawkesIntensityOfMeasure`, `hawkesKernelOfMeasure`, `hawkesIntensityOfMeasure_nonneg`,
  `hawkesIntensityOfMeasure_le_of_bdd`, `hawkesIntensityOfMeasure_mono`,
  `hawkesIntensityOfMeasure_pointMeasure_eq_sum_range`.
- **Configuration-space Picard thinning and fixed-point uniqueness**:
  `hawkesIntensityENN`, `hawkesAcceptSet`, `hawkesAcceptSet_eq_of_bdd`, `hawkesThinStep`,
  `truncCfg`, `hawkesThinStep_truncCfg_eq_of_locallyFinite`, `hawkesThinIter`,
  `monotone_hawkesThinIter`, `hawkesThinnedMeasureCfg`, `hawkesIntensityCfg`,
  `hawkesThinnedMeasureCfg_eq_of_fixedPoint`.

## Source correspondence

`arXiv:2510.24293v1`, Section 2:
- Section 2.1 `(2.3)`: `hawkesIntensityOfMeasure`, `hawkesKernelOfMeasure`.
- Section 2.3 `(2.7)`–`(2.9)`: `hawkesAcceptSet`, `hawkesThinnedMeasureCfg`, `hawkesIntensityCfg`,
  `hawkesThinnedMeasureCfg_eq_of_fixedPoint`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

/-! ### 1. Causal Marked Hawkes Intensity and Kernel -/

section HawkesIntensity

/-- Causal marked Hawkes intensity
$\lambda(t) = m + \int_{(0, t) \times \mathcal{X}} f(t - s, x)\,\nu(ds, dx)$ for $t \ge 0$
and $0$ for $t < 0$. -/
def hawkesIntensityOfMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (ν : Measure (ℝ × 𝒳)) (t : ℝ) : ℝ :=
  if t < 0 then 0 else m + ∫ p in Ioo 0 t ×ˢ univ, f (t - p.1, p.2) ∂ν

/-- Definitional unfolding of `hawkesIntensityOfMeasure`. -/
theorem hawkesIntensityOfMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (ν : Measure (ℝ × 𝒳)) :
    hawkesIntensityOfMeasure m f ν =
      fun t ↦ if t < 0 then 0 else m + ∫ p in Ioo 0 t ×ˢ univ, f (t - p.1, p.2) ∂ν := by rfl

@[simp, grind =] theorem hawkesIntensityOfMeasure_of_neg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (ν : Measure (ℝ × 𝒳)) {t : ℝ} (ht : t < 0) :
    hawkesIntensityOfMeasure m f ν t = 0 := by
  rw [hawkesIntensityOfMeasure_def]; simp [ht]

@[simp, grind =] theorem hawkesIntensityOfMeasure_of_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (ν : Measure (ℝ × 𝒳)) {t : ℝ} (ht : 0 ≤ t) :
    hawkesIntensityOfMeasure m f ν t = m + ∫ p in Ioo 0 t ×ˢ univ, f (t - p.1, p.2) ∂ν := by
  rw [hawkesIntensityOfMeasure_def]; simp [not_lt.mpr ht]

@[grind =] theorem hawkesIntensityOfMeasure_zero {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (ν : Measure (ℝ × 𝒳)) :
    hawkesIntensityOfMeasure m f ν 0 = m := by
  rw [hawkesIntensityOfMeasure_of_nonneg m f ν le_rfl]
  simp

/-- Pointwise nonnegativity of `hawkesIntensityOfMeasure` when $m \ge 0$ and $f \ge 0$. -/
theorem hawkesIntensityOfMeasure_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℝ} (hm : 0 ≤ m)
    {f : ℝ × 𝒳 → ℝ} (hf₀ : ∀ t x, 0 ≤ f (t, x)) (ν : Measure (ℝ × 𝒳)) (t : ℝ) :
    0 ≤ hawkesIntensityOfMeasure m f ν t := by
  by_cases ht : t < 0
  · simp [ht]
  · rw [hawkesIntensityOfMeasure_of_nonneg m f ν (not_lt.mp ht)]
    exact add_nonneg hm (setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ)
      fun p _ ↦ hf₀ (t - p.1) p.2)

private lemma integrableOn_hawkesShift_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳]
    {f : ℝ × 𝒳 → ℝ} {B : ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hB : ∀ t x, f (t, x) ≤ B) {ν : Measure (ℝ × 𝒳)} {t : ℝ}
    (hfin : ν (Ioo 0 t ×ˢ univ) < ⊤) :
    IntegrableOn (fun p : ℝ × 𝒳 ↦ f (t - p.1, p.2)) (Ioo 0 t ×ˢ univ) ν := by
  have hmeas : MeasurableSet (Ioo 0 t ×ˢ (univ : Set 𝒳)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have : IsFiniteMeasure (ν.restrict (Ioo 0 t ×ˢ univ)) := ⟨by simpa [hmeas] using hfin⟩
  exact (integrable_const (max B 0)).mono'
    (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ (t - p.1) p.2)]
      exact (hB (t - p.1) p.2).trans (le_max_left B 0))

/-- Linear upper bound $\lambda(t) \le m + B\,\nu((0, t) \times \mathcal{X})$ when
$0 \le f \le B$ and $\nu((0, t) \times \mathcal{X}) < \infty$. -/
theorem hawkesIntensityOfMeasure_le_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    {f : ℝ × 𝒳 → ℝ} {B : ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hB : ∀ t x, f (t, x) ≤ B) {ν : Measure (ℝ × 𝒳)} {t : ℝ} (ht : 0 ≤ t)
    (hfin : ν (Ioo 0 t ×ˢ univ) < ⊤) :
    hawkesIntensityOfMeasure m f ν t ≤ m + B * ν.real (Ioo 0 t ×ˢ univ) := by
  have hmeas : MeasurableSet (Ioo 0 t ×ˢ (univ : Set 𝒳)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hint := integrableOn_hawkesShift_of_bdd hf hf₀ hB hfin
  rw [hawkesIntensityOfMeasure_of_nonneg m f ν ht]
  have hle : ∫ p in Ioo 0 t ×ˢ univ, f (t - p.1, p.2) ∂ν ≤
      ∫ _ in Ioo 0 t ×ˢ univ, B ∂ν :=
    setIntegral_mono_on hint (integrableOn_const (hs := hfin.ne)) hmeas fun p _ ↦ hB (t - p.1) p.2
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
  linarith

/-- Monotonicity of `hawkesIntensityOfMeasure` in the driving point measure when $0 \le f \le B$
and $\nu_2((0, t) \times \mathcal{X}) < \infty$. -/
theorem hawkesIntensityOfMeasure_mono {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    {f : ℝ × 𝒳 → ℝ} {B : ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hB : ∀ t x, f (t, x) ≤ B) {ν₁ ν₂ : Measure (ℝ × 𝒳)} (hν : ν₁ ≤ ν₂) {t : ℝ} (ht : 0 ≤ t)
    (hfin : ν₂ (Ioo 0 t ×ˢ univ) < ⊤) :
    hawkesIntensityOfMeasure m f ν₁ t ≤ hawkesIntensityOfMeasure m f ν₂ t := by
  have hint₂ := integrableOn_hawkesShift_of_bdd hf hf₀ hB hfin
  rw [hawkesIntensityOfMeasure_of_nonneg m f ν₁ ht, hawkesIntensityOfMeasure_of_nonneg m f ν₂ ht]
  gcongr
  exact Eventually.of_forall fun p ↦ hf₀ (t - p.1) p.2

/-- `hawkesIntensityOfMeasure m f ν t` depends on `ν` only through
`ν.restrict (Ioo 0 t ×ˢ univ)`. -/
theorem hawkesIntensityOfMeasure_eq_of_restrict_Ioo {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) {ν₁ ν₂ : Measure (ℝ × 𝒳)} {t : ℝ}
    (h : ν₁.restrict (Ioo 0 t ×ˢ univ) = ν₂.restrict (Ioo 0 t ×ˢ univ)) :
    hawkesIntensityOfMeasure m f ν₁ t = hawkesIntensityOfMeasure m f ν₂ t := by
  by_cases ht : t < 0
  · simp [ht]
  · rw [hawkesIntensityOfMeasure_of_nonneg m f ν₁ (not_lt.mp ht),
      hawkesIntensityOfMeasure_of_nonneg m f ν₂ (not_lt.mp ht), h]

/-- Finite-sum evaluation of `hawkesIntensityOfMeasure m f (N.pointMeasure ω) t` on any horizon
$0 \le t \le T$ along a non-explosive sample path. -/
theorem hawkesIntensityOfMeasure_pointMeasure_eq_sum_range {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (N : MarkedPointProcess Ω 𝒳) (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    hawkesIntensityOfMeasure m f (N.pointMeasure ω) t =
      m + ∑ k ∈ Finset.range (N.totalCountNat T ω),
        if (N.jumpTime k ω).toReal < t then
          (N.mark k ω).elim 0 fun x ↦ f (t - (N.jumpTime k ω).toReal, x)
        else 0 := by
  rw [hawkesIntensityOfMeasure_of_nonneg m f (N.pointMeasure ω) ht,
    N.restrict_Ioo_prod_univ_eq_sum_range_of_le ht htT hexp, integral_finsetSum_measure]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hlt
    · cases N.mark k ω with
      | none => simp
      | some x =>
        have hfm : StronglyMeasurable fun p : ℝ × 𝒳 ↦ f (t - p.1, p.2) :=
          (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).stronglyMeasurable
        simp [integral_dirac' _ _ hfm]
    · simp
  · intro k _
    split_ifs with hlt
    · cases N.mark k ω with
      | none => simp
      | some x =>
        have hfm : StronglyMeasurable fun p : ℝ × 𝒳 ↦ f (t - p.1, p.2) :=
          (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).stronglyMeasurable
        exact integrable_dirac' hfm (by simp)
    · simp

/-- Marked Hawkes intensity kernel
$\kappa(t, A) = \lambda(t)\,\mathbb{Q}(A)$ (`\eqref{eq:kappa-G}`, `\eqref{j-9-1}`). -/
def hawkesKernelOfMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (Q : Measure 𝒳) (ν : Measure (ℝ × 𝒳)) (t : ℝ) (A : Set 𝒳) : ℝ :=
  hawkesIntensityOfMeasure m f ν t * Q.real A

/-- Definitional unfolding of `hawkesKernelOfMeasure`. -/
theorem hawkesKernelOfMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (Q : Measure 𝒳) (ν : Measure (ℝ × 𝒳)) (t : ℝ) (A : Set 𝒳) :
    hawkesKernelOfMeasure m f Q ν t A = hawkesIntensityOfMeasure m f ν t * Q.real A := by rfl

/-- Total intensity identity $\kappa(t, \mathcal{X}) = \lambda(t)$ when $\mathbb{Q}$ is a
probability measure. -/
@[simp] theorem hawkesKernelOfMeasure_univ {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (Q : Measure 𝒳) [IsProbabilityMeasure Q] (ν : Measure (ℝ × 𝒳)) (t : ℝ) :
    hawkesKernelOfMeasure m f Q ν t univ = hawkesIntensityOfMeasure m f ν t := by
  simp [hawkesKernelOfMeasure_def]

end HawkesIntensity

/-! ### 2. Configuration-Space Picard Thinning and Fixed-Point Uniqueness -/

section ConfigThinning

/-- Extended-nonnegative causal Hawkes intensity
$\lambda_{\mathrm{ENN}}(t) = m + \int^-_{(0, t) \times \mathcal{X}} f(t - s, x)\,\nu(ds, dx)$ for
$t \ge 0$ and $0$ for $t < 0$, unconditionally monotone in $\nu$. -/
def hawkesIntensityENN {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (ν : Measure (ℝ × 𝒳)) (t : ℝ) : ℝ≥0∞ :=
  if t < 0 then 0
  else ENNReal.ofReal m + ∫⁻ p in Ioo 0 t ×ˢ univ, ENNReal.ofReal (f (t - p.1, p.2)) ∂ν

@[simp] theorem hawkesIntensityENN_of_neg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (ν : Measure (ℝ × 𝒳)) {t : ℝ} (ht : t < 0) :
    hawkesIntensityENN m f ν t = 0 := by
  simp [hawkesIntensityENN, ht]

@[simp] theorem hawkesIntensityENN_of_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (ν : Measure (ℝ × 𝒳)) {t : ℝ} (ht : 0 ≤ t) :
    hawkesIntensityENN m f ν t =
      ENNReal.ofReal m + ∫⁻ p in Ioo 0 t ×ˢ univ, ENNReal.ofReal (f (t - p.1, p.2)) ∂ν := by
  simp [hawkesIntensityENN, not_lt.mpr ht]

/-- Unconditional monotonicity of `hawkesIntensityENN` in the driving point measure. -/
theorem hawkesIntensityENN_mono {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    {ν₁ ν₂ : Measure (ℝ × 𝒳)} (hν : ν₁ ≤ ν₂) (t : ℝ) :
    hawkesIntensityENN m f ν₁ t ≤ hawkesIntensityENN m f ν₂ t := by
  by_cases ht : t < 0
  · simp [ht]
  · simp only [hawkesIntensityENN_of_nonneg m f _ (not_lt.mp ht)]
    gcongr

/-- `hawkesIntensityENN m f ν t` depends on `ν` only through `ν.restrict (Ioo 0 t ×ˢ univ)`. -/
theorem hawkesIntensityENN_eq_of_restrict_Ioo {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) {ν₁ ν₂ : Measure (ℝ × 𝒳)} {t : ℝ}
    (h : ν₁.restrict (Ioo 0 t ×ˢ univ) = ν₂.restrict (Ioo 0 t ×ˢ univ)) :
    hawkesIntensityENN m f ν₁ t = hawkesIntensityENN m f ν₂ t := by
  by_cases ht : t < 0
  · simp [ht]
  · simp [hawkesIntensityENN_of_nonneg m f _ (not_lt.mp ht), h]

/-- Coincidence `ENNReal.ofReal (hawkesIntensityOfMeasure m f ν t) = hawkesIntensityENN m f ν t`
whenever $m \ge 0$, $0 \le f \le B$, and $\nu((0, t) \times \mathcal{X}) < \infty$. -/
theorem ofReal_hawkesIntensityOfMeasure_eq_hawkesIntensityENN {𝒳 : Type*} [MeasurableSpace 𝒳]
    {m B : ℝ} (hm : 0 ≤ m) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hB : ∀ t x, f (t, x) ≤ B) {ν : Measure (ℝ × 𝒳)} {t : ℝ}
    (hfin : ∀ s ≥ 0, ν (Ioo 0 s ×ˢ univ) < ⊤) :
    ENNReal.ofReal (hawkesIntensityOfMeasure m f ν t) = hawkesIntensityENN m f ν t := by
  by_cases ht : t < 0
  · simp [ht]
  · have ht0 : 0 ≤ t := not_lt.mp ht
    have hmeas : MeasurableSet (Ioo 0 t ×ˢ (univ : Set 𝒳)) :=
      measurableSet_Ioo.prod MeasurableSet.univ
    have hint := integrableOn_hawkesShift_of_bdd hf hf₀ hB (hfin t ht0)
    have hint_nn : 0 ≤ ∫ p in Ioo 0 t ×ˢ univ, f (t - p.1, p.2) ∂ν :=
      setIntegral_nonneg hmeas fun p _ ↦ hf₀ (t - p.1) p.2
    rw [hawkesIntensityOfMeasure_of_nonneg m f ν ht0, hawkesIntensityENN_of_nonneg m f ν ht0,
      ENNReal.ofReal_add hm hint_nn,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun p ↦ hf₀ (t - p.1) p.2)]

/-- Subgraph acceptance region $\{(s, (x, z)) : 0 < s,\ 0 < z \le \lambda_\nu(s)\}$ on Poisson
configuration space $\mathbb{R} \times (\mathcal{X} \times \mathbb{R})$. -/
def hawkesAcceptSet {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (ν : Measure (ℝ × 𝒳)) : Set (ℝ × (𝒳 × ℝ)) :=
  {p : ℝ × (𝒳 × ℝ) | 0 < p.1 ∧ 0 < p.2.2 ∧ ENNReal.ofReal p.2.2 ≤ hawkesIntensityENN m f ν p.1}

/-- Definitional unfolding of `hawkesAcceptSet`. -/
theorem hawkesAcceptSet_def {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (ν : Measure (ℝ × 𝒳)) :
    hawkesAcceptSet m f ν =
      {p : ℝ × (𝒳 × ℝ) |
        0 < p.1 ∧ 0 < p.2.2 ∧ ENNReal.ofReal p.2.2 ≤ hawkesIntensityENN m f ν p.1} := by
  rfl

/-- Equivalence between `hawkesAcceptSet` and the real-valued subgraph
$\{0 < s,\ 0 < z \le \lambda_\nu(s)\}$ on locally finite point measures. -/
theorem hawkesAcceptSet_eq_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳] {m B : ℝ} (hm : 0 ≤ m)
    {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hB : ∀ t x, f (t, x) ≤ B) {ν : Measure (ℝ × 𝒳)}
    (hfin : ∀ s ≥ 0, ν (Ioo 0 s ×ˢ univ) < ⊤) :
    hawkesAcceptSet m f ν =
      {p : ℝ × (𝒳 × ℝ) | 0 < p.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ hawkesIntensityOfMeasure m f ν p.1} := by
  ext p
  simp only [hawkesAcceptSet, mem_ofPred_eq,
    ← ofReal_hawkesIntensityOfMeasure_eq_hawkesIntensityENN hm hf hf₀ hB hfin]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ENNReal.ofReal_le_ofReal_iff (hawkesIntensityOfMeasure_nonneg hm hf₀ ν p.1)

/-- One-step thinning map sending a configuration $\mu$ on
$\mathbb{R} \times (\mathcal{X} \times \mathbb{R})$ and intensity measure $\nu$ to the projected
accepted point measure on $\mathbb{R} \times \mathcal{X}$. -/
def hawkesThinStep {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) (ν : Measure (ℝ × 𝒳)) : Measure (ℝ × 𝒳) :=
  (μ.restrict (hawkesAcceptSet m f ν)).map (fun p ↦ (p.1, p.2.1))

/-- Definitional unfolding of `hawkesThinStep`. -/
theorem hawkesThinStep_def {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) (ν : Measure (ℝ × 𝒳)) :
    hawkesThinStep m f μ ν =
      (μ.restrict (hawkesAcceptSet m f ν)).map (fun p ↦ (p.1, p.2.1)) := by rfl

/-- Open-sublevel box `(0, N+1] × (univ × (0, N+1])` where `μ` has mass `≤ M` on
`(0, q) × (univ × (0, N+1])` for some rational `q > p.1`. -/
def cfgOpenSublevel (𝒳 : Type*) [MeasurableSpace 𝒳] (N M : ℕ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) : Set (ℝ × (𝒳 × ℝ)) :=
  {p : ℝ × (𝒳 × ℝ) |
    0 < p.1 ∧ p.1 ≤ ((N + 1 : ℕ) : ℝ) ∧ 0 < p.2.2 ∧ p.2.2 ≤ ((N + 1 : ℕ) : ℝ) ∧
    ∃ q : ℚ, p.1 < (q : ℝ) ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ∧
      μ (Ioo 0 (q : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ≤ ((M : ℕ) : ℝ≥0∞)}

/-- Definitional unfolding of `cfgOpenSublevel`. -/
theorem cfgOpenSublevel_def (𝒳 : Type*) [MeasurableSpace 𝒳] (N M : ℕ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    cfgOpenSublevel 𝒳 N M μ =
      {p : ℝ × (𝒳 × ℝ) |
        0 < p.1 ∧ p.1 ≤ ((N + 1 : ℕ) : ℝ) ∧ 0 < p.2.2 ∧ p.2.2 ≤ ((N + 1 : ℕ) : ℝ) ∧
        ∃ q : ℚ, p.1 < (q : ℝ) ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ∧
          μ (Ioo 0 (q : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ≤ ((M : ℕ) : ℝ≥0∞)} := by
  rfl

theorem measurableSet_cfgOpenSublevel (𝒳 : Type*) [MeasurableSpace 𝒳] (N M : ℕ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    MeasurableSet (cfgOpenSublevel 𝒳 N M μ) := by
  have heq : cfgOpenSublevel 𝒳 N M μ =
      (Ioc 0 ((N + 1 : ℕ) : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ∩
        ⋃ q : ℚ, {p : ℝ × (𝒳 × ℝ) | p.1 < (q : ℝ) ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ∧
          μ (Ioo 0 (q : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ≤ ((M : ℕ) : ℝ≥0∞)} := by
    ext p
    simp only [cfgOpenSublevel, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Ioc, mem_univ, true_and,
      mem_iUnion]
    tauto
  rw [heq]
  refine (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)).inter
    (MeasurableSet.iUnion fun _ ↦ ?_)
  exact (measurableSet_lt measurable_fst measurable_const).inter
    ((MeasurableSet.const _).inter (MeasurableSet.const _))

theorem measure_cfgOpenSublevel_le (𝒳 : Type*) [MeasurableSpace 𝒳] (N M : ℕ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    μ (cfgOpenSublevel 𝒳 N M μ) ≤ ((M : ℕ) : ℝ≥0∞) := by
  let Qv : Set ℚ :=
    {q : ℚ | (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ∧
      μ (Ioo 0 (q : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ≤ ((M : ℕ) : ℝ≥0∞)}
  have hsub : cfgOpenSublevel 𝒳 N M μ ⊆
      (⋃ q ∈ Qv, Ioo (0 : ℝ) (q : ℝ)) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ)) := by
    rintro p ⟨hp1, _, hp2, hp2N, q, hpq, hqN, hqM⟩
    exact ⟨mem_biUnion ⟨hqN, hqM⟩ ⟨hp1, hpq⟩, trivial, hp2, hp2N⟩
  refine (measure_mono hsub).trans ?_
  by_cases hne : Qv.Nonempty
  · have hcount : Countable Qv := Subtype.countable
    have hne_sub : Nonempty Qv := hne.to_subtype
    let e : ℕ → Qv := (exists_surjective_nat Qv).choose
    have he : Surjective e := (exists_surjective_nat Qv).choose_spec
    let qmax : ℕ → Qv := fun k ↦ Nat.rec (e 0) (fun n acc ↦
      if (acc.1 : ℝ) ≤ (e (n + 1)).1 then e (n + 1) else acc) k
    have hqmax_mono : Monotone (fun k ↦ ((qmax k).1 : ℝ)) :=
      monotone_nat_of_le_succ fun n ↦ by
        dsimp only [qmax]
        split_ifs with h
        · exact h
        · exact le_rfl
    have hunion_eq : (⋃ q ∈ Qv, Ioo (0 : ℝ) (q : ℝ)) = ⋃ k : ℕ, Ioo (0 : ℝ) ((qmax k).1 : ℝ) := by
      refine Subset.antisymm (iUnion₂_subset fun q hq ↦ ?_) (iUnion_subset fun k ↦ ?_)
      · obtain ⟨k, hk⟩ := he ⟨q, hq⟩
        have hle : (q : ℝ) ≤ ((qmax k).1 : ℝ) := by
          cases k with
          | zero => simp [qmax, hk]
          | succ m =>
              dsimp only [qmax]
              split_ifs with h
              · simp [hk]
              · have hlt : ((e (m + 1)).1 : ℝ) < ((qmax m).1 : ℝ) := lt_of_not_ge h
                rw [hk] at hlt
                exact hlt.le
        exact (Ioo_subset_Ioo_right hle).trans
          (subset_iUnion (fun k ↦ Ioo (0 : ℝ) ((qmax k).1 : ℝ)) k)
      · exact subset_biUnion_of_mem (u := fun q : ℚ ↦ Ioo (0 : ℝ) (q : ℝ)) (qmax k).2
    have hprod : (⋃ k : ℕ, Ioo (0 : ℝ) ((qmax k).1 : ℝ)) ×ˢ
        ((univ : Set 𝒳) ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ)) =
        ⋃ k : ℕ, Ioo (0 : ℝ) ((qmax k).1 : ℝ) ×ˢ ((univ : Set 𝒳) ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ)) :=
      iUnion_prod_const
    rw [hunion_eq, hprod]
    have hmono_sets : Monotone (fun k : ℕ ↦
        Ioo (0 : ℝ) ((qmax k).1 : ℝ) ×ˢ ((univ : Set 𝒳) ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) :=
      fun _ _ hij ↦ Set.prod_mono (Ioo_subset_Ioo_right (hqmax_mono hij)) Subset.rfl
    rw [hmono_sets.measure_iUnion]
    exact iSup_le fun k ↦ (qmax k).2.2
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Canonical denumerable equivalence `ℕ ≃ ℕ × ℕ` used to disjointify open-sublevel boxes. -/
def enumNatProd : ℕ ≃ ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ)).symm

/-- Disjointified `k`-th open-sublevel cell in the countable exhaustion of finite-mass regions. -/
def cfgDisjointCell (𝒳 : Type*) [MeasurableSpace 𝒳] (k : ℕ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) : Set (ℝ × (𝒳 × ℝ)) :=
  cfgOpenSublevel 𝒳 (enumNatProd k).1 (enumNatProd k).2 μ \
    ⋃ j ∈ Finset.range k, cfgOpenSublevel 𝒳 (enumNatProd j).1 (enumNatProd j).2 μ

/-- Definitional unfolding of `cfgDisjointCell`. -/
theorem cfgDisjointCell_def (𝒳 : Type*) [MeasurableSpace 𝒳] (k : ℕ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    cfgDisjointCell 𝒳 k μ =
      cfgOpenSublevel 𝒳 (enumNatProd k).1 (enumNatProd k).2 μ \
        ⋃ j ∈ Finset.range k, cfgOpenSublevel 𝒳 (enumNatProd j).1 (enumNatProd j).2 μ := by rfl

theorem measurableSet_cfgDisjointCell (𝒳 : Type*) [MeasurableSpace 𝒳] (k : ℕ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    MeasurableSet (cfgDisjointCell 𝒳 k μ) :=
  (measurableSet_cfgOpenSublevel 𝒳 _ _ μ).diff
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_cfgOpenSublevel 𝒳 _ _ μ)

theorem pairwise_disjoint_cfgDisjointCell (𝒳 : Type*) [MeasurableSpace 𝒳]
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    Pairwise (Disjoint on fun k ↦ cfgDisjointCell 𝒳 k μ) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this 𝒳 μ hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  change Disjoint (cfgDisjointCell 𝒳 i μ) (cfgDisjointCell 𝒳 j μ)
  rw [disjoint_left]
  intro p hpi hpj
  exact hpj.2 (mem_biUnion (Finset.mem_range.mpr hlt) hpi.1)

theorem iUnion_cfgDisjointCell_eq (𝒳 : Type*) [MeasurableSpace 𝒳]
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    (⋃ k : ℕ, cfgDisjointCell 𝒳 k μ) =
      ⋃ nm : ℕ × ℕ, cfgOpenSublevel 𝒳 nm.1 nm.2 μ := by
  refine Subset.antisymm
    (iUnion_subset fun k ↦ sdiff_subset.trans
      (subset_iUnion (fun nm : ℕ × ℕ ↦ cfgOpenSublevel 𝒳 nm.1 nm.2 μ) (enumNatProd k))) ?_
  rintro p hp
  rcases mem_iUnion.mp hp with ⟨nm, hnm⟩
  have hex : ∃ k : ℕ, p ∈ cfgOpenSublevel 𝒳 (enumNatProd k).1 (enumNatProd k).2 μ :=
    ⟨enumNatProd.symm nm, by simpa using hnm⟩
  classical
  let k₀ := Nat.find hex
  refine mem_iUnion.mpr ⟨k₀, Nat.find_spec hex, ?_⟩
  simp only [mem_iUnion, Finset.mem_range, not_exists]
  intro j hj hjp
  exact Nat.find_min hex hj hjp

/-- Sigma-finite truncation of a configuration measure `μ` on
$\mathbb{R} \times (\mathcal{X} \times \mathbb{R})$ that preserves every locally finite
configuration on $(0, \infty) \times \mathcal{X} \times (0, \infty)$ while remaining Giry-measurable
and s-finite on arbitrary measures. -/
def truncCfg {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure (ℝ × (𝒳 × ℝ))) :
    Measure (ℝ × (𝒳 × ℝ)) :=
  Measure.sum fun k : ℕ ↦ μ.restrict (cfgDisjointCell 𝒳 k μ)

/-- Definitional unfolding of `truncCfg`. -/
theorem truncCfg_def {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure (ℝ × (𝒳 × ℝ))) :
    truncCfg μ = Measure.sum fun k : ℕ ↦ μ.restrict (cfgDisjointCell 𝒳 k μ) := by rfl

theorem truncCfg_le {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure (ℝ × (𝒳 × ℝ))) :
    truncCfg μ ≤ μ := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [truncCfg, Measure.sum_apply _ hE]
  simp_rw [Measure.restrict_apply hE]
  rw [← measure_iUnion
    (fun i j hij ↦ (pairwise_disjoint_cfgDisjointCell 𝒳 μ hij).mono
      inter_subset_right inter_subset_right)
    (fun k ↦ hE.inter (measurableSet_cfgDisjointCell 𝒳 k μ)),
    ← inter_iUnion]
  exact measure_mono inter_subset_left

theorem truncCfg_eq_restrict_Ioi_of_locallyFinite {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure (ℝ × (𝒳 × ℝ))}
    (hfin : ∀ T : ℕ, μ (Ioc 0 (T : ℝ) ×ˢ (univ ×ˢ Ioc 0 (T : ℝ))) < ⊤) :
    truncCfg μ = μ.restrict (Ioi 0 ×ˢ (univ ×ˢ Ioi 0)) := by
  have hcover : (⋃ nm : ℕ × ℕ, cfgOpenSublevel 𝒳 nm.1 nm.2 μ) =
      Ioi (0 : ℝ) ×ˢ (univ ×ˢ Ioi (0 : ℝ)) := by
    refine Subset.antisymm (iUnion_subset fun nm p hp ↦ ⟨hp.1, trivial, hp.2.2.1⟩) ?_
    rintro p ⟨hp1, _, hp2⟩
    obtain ⟨q, hpq⟩ := exists_rat_gt p.1
    obtain ⟨N, hN⟩ := exists_nat_gt (max (q : ℝ) p.2.2)
    have hqN : (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
      ((le_max_left _ _).trans_lt (hN.trans (by push_cast; linarith))).le
    have hp2N : p.2.2 ≤ ((N + 1 : ℕ) : ℝ) :=
      ((le_max_right _ _).trans_lt (hN.trans (by push_cast; linarith))).le
    have hbox_fin : μ (Ioc 0 ((N + 1 : ℕ) : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) < ⊤ :=
      hfin (N + 1)
    obtain ⟨M, hM⟩ := exists_nat_ge
      (μ (Ioc 0 ((N + 1 : ℕ) : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ)))).toReal
    have hM' : μ (Ioo 0 (q : ℝ) ×ˢ ((univ : Set 𝒳) ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ≤
        ((M : ℕ) : ℝ≥0∞) := by
      have hsub : Ioo 0 (q : ℝ) ×ˢ ((univ : Set 𝒳) ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ)) ⊆
          Ioc 0 ((N + 1 : ℕ) : ℝ) ×ˢ ((univ : Set 𝒳) ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ)) :=
        Set.prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hqN)) Subset.rfl
      refine (measure_mono hsub).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hbox_fin.ne]
      exact ENNReal.ofReal_le_ofReal hM
    exact mem_iUnion.mpr ⟨(N, M), hp1, hpq.le.trans hqN, hp2, hp2N, q, hpq, hqN, hM'⟩
  ext E hE
  rw [truncCfg, Measure.sum_apply _ hE, Measure.restrict_apply hE]
  simp_rw [Measure.restrict_apply hE]
  rw [← measure_iUnion
    (fun i j hij ↦ (pairwise_disjoint_cfgDisjointCell 𝒳 μ hij).mono
      inter_subset_right inter_subset_right)
    (fun k ↦ hE.inter (measurableSet_cfgDisjointCell 𝒳 k μ)),
    ← inter_iUnion, iUnion_cfgDisjointCell_eq, hcover]

/-- On locally finite configurations, `hawkesThinStep` on `truncCfg μ` coincides with
`hawkesThinStep` on `μ`. -/
theorem hawkesThinStep_truncCfg_eq_of_locallyFinite {𝒳 : Type*} [MeasurableSpace 𝒳]
    (m : ℝ) (f : ℝ × 𝒳 → ℝ) {μ : Measure (ℝ × (𝒳 × ℝ))}
    (hfin : ∀ T : ℕ, μ (Ioc 0 (T : ℝ) ×ˢ (univ ×ˢ Ioc 0 (T : ℝ))) < ⊤)
    (ν : Measure (ℝ × 𝒳)) :
    hawkesThinStep m f (truncCfg μ) ν = hawkesThinStep m f μ ν := by
  rw [hawkesThinStep, hawkesThinStep, truncCfg_eq_restrict_Ioi_of_locallyFinite hfin]
  congr 1
  ext E hE
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE, Measure.restrict_apply'
    (measurableSet_Ioi.prod (MeasurableSet.univ.prod measurableSet_Ioi))]
  congr 1
  ext p
  simp only [mem_inter_iff, hawkesAcceptSet, mem_ofPred_eq, mem_prod, mem_Ioi, mem_univ, true_and]
  tauto

/-- $k$-th Picard thinning iterate on
$\mathrm{Measure}(\mathbb{R} \times (\mathcal{X} \times \mathbb{R}))$,
starting from the zero measure at $k = 0$ and acting on `truncCfg μ`. -/
def hawkesThinIter {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) : ℕ → Measure (ℝ × 𝒳)
  | 0 => 0
  | k + 1 => hawkesThinStep m f (truncCfg μ) (hawkesThinIter m f μ k)

/-- Zero-th Picard thinning iterate `hawkesThinIter m f μ 0 = 0`. -/
@[simp] theorem hawkesThinIter_zero {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    hawkesThinIter m f μ 0 = 0 := rfl

/-- Successor step of the Picard thinning iterate `hawkesThinIter`. -/
theorem hawkesThinIter_succ {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) (k : ℕ) :
    hawkesThinIter m f μ (k + 1) = hawkesThinStep m f (truncCfg μ) (hawkesThinIter m f μ k) := rfl

/-- Unconditional monotonicity of `hawkesThinStep` in the driving point measure. -/
theorem hawkesThinStep_mono_le {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) {ν₁ ν₂ : Measure (ℝ × 𝒳)} (hν : ν₁ ≤ ν₂) :
    hawkesThinStep m f μ ν₁ ≤ hawkesThinStep m f μ ν₂ := by
  have hproj : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine Measure.map_mono (Measure.restrict_mono_set μ fun p hp ↦ ?_) hproj
  exact ⟨hp.1, hp.2.1, hp.2.2.trans (hawkesIntensityENN_mono m f hν p.1)⟩

/-- Monotonicity of the Picard thinning iterates `hawkesThinIter m f μ k` in `k`. -/
theorem monotone_hawkesThinIter {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    Monotone (hawkesThinIter m f μ) :=
  monotone_nat_of_le_succ fun k ↦ by
    induction k with
    | zero => exact Measure.zero_le _
    | succ n ihn => exact hawkesThinStep_mono_le m f (truncCfg μ) ihn

/-- Monotone supremum measure `E ↦ ⨆ k, ν k E` of a monotone sequence of measures. -/
def monotoneSupMeasure {α : Type*} [MeasurableSpace α] (ν : ℕ → Measure α)
    (hmono : Monotone ν) : Measure α :=
  Measure.ofMeasurable (fun E _ ↦ ⨆ k : ℕ, ν k E) (by simp) fun g hg hdisj ↦ by
    simp_rw [measure_iUnion hdisj hg, ← lintegral_count]
    exact (lintegral_iSup (fun _ ↦ measurable_from_top)
      (fun i j hij n ↦ (hmono hij) (g n))).symm

private theorem monotoneSupMeasure_apply {α : Type*} [MeasurableSpace α] {ν : ℕ → Measure α}
    (hmono : Monotone ν) {E : Set α} (hE : MeasurableSet E) :
    monotoneSupMeasure ν hmono E = ⨆ k : ℕ, ν k E :=
  Measure.ofMeasurable_apply _ hE

/-- Limit thinned point measure $\bigsqcup_{k \in \mathbb{N}} \nu_k(\mu)$ on
$\mathbb{R} \times \mathcal{X}$. -/
def hawkesThinnedMeasureCfg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) : Measure (ℝ × 𝒳) :=
  monotoneSupMeasure (hawkesThinIter m f μ) (monotone_hawkesThinIter m f μ)

/-- Pointwise evaluation of `hawkesThinnedMeasureCfg` on measurable sets as the monotone supremum
of the Picard iterates. -/
theorem hawkesThinnedMeasureCfg_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) {E : Set (ℝ × 𝒳)} (hE : MeasurableSet E) :
    hawkesThinnedMeasureCfg m f μ E = ⨆ k : ℕ, hawkesThinIter m f μ k E :=
  monotoneSupMeasure_apply (monotone_hawkesThinIter m f μ) hE

/-- Every Picard iterate `hawkesThinIter m f μ k` is bounded above by
`hawkesThinnedMeasureCfg m f μ`. -/
theorem hawkesThinIter_le_hawkesThinnedMeasureCfg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (μ : Measure (ℝ × (𝒳 × ℝ))) (k : ℕ) :
    hawkesThinIter m f μ k ≤ hawkesThinnedMeasureCfg m f μ := by
  intro E
  have h1 : hawkesThinIter m f μ k E ≤
      hawkesThinIter m f μ k (toMeasurable (hawkesThinnedMeasureCfg m f μ) E) :=
    measure_mono (subset_toMeasurable _ E)
  refine h1.trans ?_
  rw [← measure_toMeasurable E,
    hawkesThinnedMeasureCfg_apply m f μ (measurableSet_toMeasurable _ E)]
  exact le_iSup
    (fun n ↦ hawkesThinIter m f μ n (toMeasurable (hawkesThinnedMeasureCfg m f μ) E)) k

/-- Configuration-space causal Hawkes intensity $\lambda_{\mathrm{cfg}}(m, f, \mu, t)$. -/
def hawkesIntensityCfg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) (t : ℝ) : ℝ :=
  hawkesIntensityOfMeasure m f (hawkesThinnedMeasureCfg m f μ) t

/-- Definitional unfolding of `hawkesIntensityCfg`. -/
theorem hawkesIntensityCfg_def {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) (t : ℝ) :
    hawkesIntensityCfg m f μ t =
      hawkesIntensityOfMeasure m f (hawkesThinnedMeasureCfg m f μ) t := by rfl

private lemma nat_monotone_bdd_stabilizes {u : ℕ → ℕ} (hmono : Monotone u)
    {M : ℕ} (hbdd : ∀ k, u k ≤ M) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, u k = u k₀ := by
  have hrange : (range u).Finite :=
    (Set.finite_le_nat M).subset (by rintro _ ⟨k, rfl⟩; exact hbdd k)
  obtain ⟨m, ⟨k₀, rfl⟩, hmax⟩ := hrange.exists_maximal ⟨u 0, 0, rfl⟩
  refine ⟨k₀, fun k hk ↦ le_antisymm ?_ (hmono hk)⟩
  by_contra hlt
  have hne : u k₀ ≠ u k := ne_of_lt (not_le.mp hlt)
  exact hne (le_antisymm (hmono hk) (hmax ⟨k, rfl⟩ (hmono hk)))

private lemma restrict_eq_of_le_of_apply_eq {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hle : μ₁ ≤ μ₂) {S : Set α} (hS : MeasurableSet S)
    (hfin : μ₂ S < ⊤) (heq : μ₁ S = μ₂ S) :
    μ₁.restrict S = μ₂.restrict S := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE, Set.inter_comm E S]
  have h1 : μ₁ (S ∩ E) ≤ μ₂ (S ∩ E) := hle (S ∩ E)
  have h2 : μ₁ (S \ E) ≤ μ₂ (S \ E) := hle (S \ E)
  have h2_fin : μ₁ (S \ E) ≠ ⊤ :=
    (h2.trans_lt ((measure_mono sdiff_subset).trans_lt hfin)).ne
  have hsum1 : μ₁ (S ∩ E) + μ₁ (S \ E) = μ₁ S := by
    rw [← measure_union disjoint_inf_sdiff (hS.diff hE), inter_union_sdiff]
  have hsum2 : μ₂ (S ∩ E) + μ₂ (S \ E) = μ₂ S := by
    rw [← measure_union disjoint_inf_sdiff (hS.diff hE), inter_union_sdiff]
  refine le_antisymm h1 ?_
  by_contra hlt
  have hlt' : μ₁ (S ∩ E) < μ₂ (S ∩ E) := not_le.mp hlt
  have hstrict : μ₁ (S ∩ E) + μ₁ (S \ E) < μ₂ (S ∩ E) + μ₂ (S \ E) :=
    ENNReal.add_lt_add_of_lt_of_le h2_fin hlt' h2
  rw [hsum1, hsum2, heq] at hstrict
  exact lt_irrefl _ hstrict

/-- Uniqueness of locally finite integer-valued fixed points of the Hawkes thinning equation
$\nu = (\mu|_{\{0 < z \le \lambda_\nu(s)\}})_*$: any such $\nu$ supported on
$(0, \infty) \times \mathcal{X}$ equals the Picard limit `hawkesThinnedMeasureCfg m f μ`. -/
theorem hawkesThinnedMeasureCfg_eq_of_fixedPoint {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℝ}
    {f : ℝ × 𝒳 → ℝ} {μ : Measure (ℝ × (𝒳 × ℝ))} {ν : Measure (ℝ × 𝒳)}
    (hμ_int : μ.IsIntegerValued)
    (hμ_fin : ∀ T : ℕ, μ (Ioc 0 (T : ℝ) ×ˢ (univ ×ˢ Ioc 0 (T : ℝ))) < ⊤)
    (hν_int : ν.IsIntegerValued)
    (hν_fin : ∀ T : ℝ, ν (Ioc 0 T ×ˢ univ) < ⊤)
    (hν_compl : ν (Ioi 0 ×ˢ univ)ᶜ = 0)
    (hfix : ν = (μ.restrict (hawkesAcceptSet m f ν)).map (fun p ↦ (p.1, p.2.1))) :
    ν = hawkesThinnedMeasureCfg m f μ := by
  let proj : ℝ × (𝒳 × ℝ) → ℝ × 𝒳 := fun p ↦ (p.1, p.2.1)
  have hproj : Measurable proj := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hiter_le (k : ℕ) : hawkesThinIter m f μ k ≤ ν := by
    induction k with
    | zero => exact Measure.zero_le ν
    | succ k ih =>
        calc hawkesThinIter m f μ (k + 1)
            = hawkesThinStep m f (truncCfg μ) (hawkesThinIter m f μ k) := rfl
          _ ≤ hawkesThinStep m f μ (hawkesThinIter m f μ k) :=
              Measure.map_mono (Measure.restrict_mono_measure (truncCfg_le μ) _) hproj
          _ ≤ hawkesThinStep m f μ ν := hawkesThinStep_mono_le m f μ ih
          _ = ν := hfix.symm
  let η : Measure (ℝ × 𝒳) := hawkesThinnedMeasureCfg m f μ
  have hη_le : η ≤ ν := Measure.le_iff.mpr fun E hE ↦ by
    rw [hawkesThinnedMeasureCfg_apply m f μ hE]
    exact iSup_le fun k ↦ hiter_le k E
  have htrunc_int : (truncCfg μ).IsIntegerValued :=
    Measure.IsIntegerValued.sum fun _ ↦ hμ_int.restrict
  have hiter_int (k : ℕ) : (hawkesThinIter m f μ k).IsIntegerValued := by
    induction k with
    | zero => exact Measure.isIntegerValued_zero
    | succ k _ => exact (htrunc_int.restrict).map
  have hη_int : η.IsIntegerValued := by
    rw [Measure.isIntegerValued_def]
    intro E hE hfin
    rw [hawkesThinnedMeasureCfg_apply m f μ hE] at hfin ⊢
    have hki (k : ℕ) : hawkesThinIter m f μ k E < ⊤ :=
      (le_iSup (fun n ↦ hawkesThinIter m f μ n E) k).trans_lt hfin
    choose n hn using fun k ↦ (hiter_int k).exists_eq_natCast hE (hki k)
    obtain ⟨M, hM⟩ := exists_nat_ge (⨆ k, hawkesThinIter m f μ k E).toReal
    have hnbdd (k : ℕ) : n k ≤ M := by
      have h1 : ((n k : ℕ) : ℝ≥0∞) ≤ ⨆ i, hawkesThinIter m f μ i E := by
        rw [← hn k]; exact le_iSup (fun i ↦ hawkesThinIter m f μ i E) k
      have h2 : (n k : ℝ) ≤ (⨆ i, hawkesThinIter m f μ i E).toReal := by
        simpa using ENNReal.toReal_mono hfin.ne h1
      exact_mod_cast h2.trans hM
    have hn_mono : Monotone n := fun i j hij ↦ by
      have h1 : ((n i : ℕ) : ℝ≥0∞) ≤ (n j : ℕ) := by
        rw [← hn i, ← hn j]; exact monotone_hawkesThinIter m f μ hij E
      exact_mod_cast h1
    obtain ⟨k₀, hk₀⟩ := nat_monotone_bdd_stabilizes hn_mono hnbdd
    refine ⟨n k₀, le_antisymm (iSup_le fun k ↦ ?_) ?_⟩
    · rw [hn k, ← hk₀ (max k k₀) (le_max_right k k₀)]
      exact_mod_cast hn_mono (le_max_left k k₀)
    · rw [← hn k₀]; exact le_iSup (fun i ↦ hawkesThinIter m f μ i E) k₀
  have hrestrict_Ioc (T : ℝ) :
      η.restrict (Ioc 0 T ×ˢ univ) = ν.restrict (Ioc 0 T ×ˢ univ) := by
    have hmeasT : MeasurableSet (Ioc 0 T ×ˢ (univ : Set 𝒳)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    let ηT : Measure (ℝ × 𝒳) := η.restrict (Ioc 0 T ×ˢ univ)
    let νT : Measure (ℝ × 𝒳) := ν.restrict (Ioc 0 T ×ˢ univ)
    have hηT_le : ηT ≤ νT := Measure.restrict_mono_measure hη_le _
    have hνT_fin : IsFiniteMeasure νT := ⟨by simpa [νT, hmeasT] using hν_fin T⟩
    have hηT_fin : IsFiniteMeasure ηT := ⟨(hηT_le univ).trans_lt (measure_lt_top νT univ)⟩
    let Δ : Measure (ℝ × 𝒳) := νT - ηT
    have hΔ_add : Δ + ηT = νT := Measure.sub_add_cancel_of_le hηT_le
    have hΔ_le : Δ ≤ νT := Measure.sub_le
    have hΔ_fin : IsFiniteMeasure Δ := ⟨(hΔ_le univ).trans_lt (measure_lt_top νT univ)⟩
    have hΔ_int : Δ.IsIntegerValued := by
      rw [Measure.isIntegerValued_def]
      intro A hA _
      have heq : Δ A + ηT A = νT A := by
        simpa only [add_apply] using congrArg (fun ρ : Measure (ℝ × 𝒳) ↦ ρ A) hΔ_add
      obtain ⟨a, ha⟩ := hη_int.restrict.exists_eq_natCast hA (measure_lt_top ηT A)
      obtain ⟨b, hb⟩ := hν_int.restrict.exists_eq_natCast hA (measure_lt_top νT A)
      rw [ha, hb] at heq
      have hab : a ≤ b := by
        have : ((a : ℕ) : ℝ≥0∞) ≤ (b : ℕ) := heq ▸ le_add_self
        exact_mod_cast this
      refine ⟨b - a, ?_⟩
      rw [ENNReal.natCast_sub]
      exact WithTop.add_right_cancel (ENNReal.natCast_ne_top a) (heq.trans (tsub_add_cancel_of_le
        (by exact_mod_cast hab)).symm)
    by_contra hne
    have hΔ_univ_ne : Δ univ ≠ 0 := by
      intro h0
      have hΔ0 : Δ = 0 := Measure.measure_univ_eq_zero.mp h0
      apply hne
      calc ηT = 0 + ηT := (zero_add _).symm
        _ = Δ + ηT := by rw [hΔ0]
        _ = νT := hΔ_add
    have hΔ_univ_ge : 1 ≤ Δ univ := hΔ_int.one_le_apply hΔ_univ_ne
    have hT_pos : 0 < T := by
      by_contra hT0
      have hemp : Ioc 0 T = ∅ := Ioc_eq_empty (by linarith)
      apply hΔ_univ_ne
      have : νT univ = 0 := by simp [νT, hemp]
      exact le_antisymm ((hΔ_le univ).trans_eq this) zero_le
    let S : Set ℝ := {t : ℝ | t ∈ Ioc 0 T ∧ 1 ≤ Δ (Ioc 0 t ×ˢ univ)}
    have hTS : T ∈ S := by
      refine ⟨⟨hT_pos, le_rfl⟩, ?_⟩
      have hcompl : Δ (Ioc 0 T ×ˢ univ)ᶜ = 0 :=
        le_antisymm ((hΔ_le _).trans_eq (by simp [νT, Measure.restrict_apply hmeasT.compl]))
          zero_le
      have hunion := measure_add_measure_compl (μ := Δ) hmeasT
      rw [hcompl, add_zero] at hunion
      rwa [hunion]
    have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1.le⟩
    let τ : ℝ := sInf S
    have hτ_le_T : τ ≤ T := csInf_le hbdd hTS
    have hτ_ge_zero : 0 ≤ τ := le_csInf ⟨T, hTS⟩ fun t ht ↦ ht.1.1.le
    have hΔ_Ioc_τ : 1 ≤ Δ (Ioc 0 τ ×ˢ univ) := by
      let U : ℕ → Set (ℝ × 𝒳) := fun n ↦ Ioc 0 (τ + 1 / ((n : ℝ) + 1)) ×ˢ univ
      have hU_meas (n : ℕ) : MeasurableSet (U n) := measurableSet_Ioc.prod MeasurableSet.univ
      have hU_anti : Antitone U := fun i j hij ↦
        Set.prod_mono (Ioc_subset_Ioc_right (by gcongr)) Subset.rfl
      have hU_inter : (⋂ n : ℕ, U n) = Ioc 0 τ ×ˢ univ := by
        ext p
        simp only [U, mem_iInter, mem_prod, mem_Ioc, mem_univ, and_true]
        refine ⟨fun hall ↦ ⟨(hall 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
          fun ⟨hp0, hpτ⟩ n ↦ ⟨hp0, by
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith⟩⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have hn2 := (hall n).2
        linarith
      rw [← hU_inter, hU_anti.measure_iInter (fun n ↦ (hU_meas n).nullMeasurableSet)
        ⟨0, measure_ne_top Δ (U 0)⟩]
      refine le_iInf fun n ↦ ?_
      obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt ⟨T, hTS⟩
        (lt_add_of_pos_right τ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact htS.2.trans (measure_mono (Set.prod_mono (Ioc_subset_Ioc_right ht_lt.le) Subset.rfl))
    have hτ_pos : 0 < τ := by
      by_contra hτ0
      have hemp : Ioc 0 τ = ∅ := Ioc_eq_empty (by linarith)
      simp [hemp] at hΔ_Ioc_τ
    have hΔ_Ioo_τ : Δ (Ioo 0 τ ×ˢ univ) = 0 := by
      let r : ℕ → ℝ := fun n ↦ τ - τ / ((n : ℝ) + 2)
      have hr_pos (n : ℕ) : 0 < r n := by
        dsimp only [r]
        have : τ / ((n : ℝ) + 2) < τ := div_lt_self hτ_pos (by linarith)
        linarith
      have hr_lt (n : ℕ) : r n < τ := by
        dsimp only [r]
        have : 0 < τ / ((n : ℝ) + 2) := by positivity
        linarith
      have hr_union : (⋃ n : ℕ, Ioc 0 (r n) ×ˢ (univ : Set 𝒳)) = Ioo 0 τ ×ˢ univ := by
        ext p
        simp only [mem_iUnion, mem_prod, mem_Ioc, mem_Ioo, mem_univ, and_true]
        refine ⟨fun ⟨n, hp0, hpr⟩ ↦ ⟨hp0, hpr.trans_lt (hr_lt n)⟩, fun ⟨hp0, hpτ⟩ ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (τ / (τ - p.1))
        refine ⟨n, hp0, ?_⟩
        dsimp only [r]
        have hsub : 0 < τ - p.1 := sub_pos.mpr hpτ
        have h1 : τ / ((n : ℝ) + 2) < τ - p.1 := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : τ < (n : ℝ) * (τ - p.1) := (div_lt_iff₀ hsub).mp hn
          nlinarith
        linarith
      rw [← hr_union, measure_iUnion_null_iff]
      intro n
      have hnotS : r n ∉ S := fun hmem ↦ not_lt_of_ge (csInf_le hbdd hmem) (hr_lt n)
      have hnot_le : ¬ (1 ≤ Δ (Ioc 0 (r n) ×ˢ univ)) := fun h1 ↦
        hnotS ⟨⟨hr_pos n, (hr_lt n).le.trans hτ_le_T⟩, h1⟩
      by_contra hne0
      exact hnot_le (hΔ_int.one_le_apply hne0)
    have hΔ_sing : 1 ≤ Δ ({τ} ×ˢ univ) := by
      have hunion : Ioc 0 τ ×ˢ (univ : Set 𝒳) = Ioo 0 τ ×ˢ univ ∪ ({τ} ×ˢ univ) := by
        ext p; simp only [mem_prod, mem_Ioc, mem_Ioo, mem_singleton_iff, mem_union, mem_univ,
          and_true]; constructor <;> rintro h
        · rcases lt_or_eq_of_le h.2 with hlt | h2
          · exact Or.inl ⟨h.1, hlt⟩
          · exact Or.inr h2
        · rcases h with ⟨h1, h2⟩ | h2
          · exact ⟨h1, h2.le⟩
          · exact ⟨h2.symm ▸ hτ_pos, h2.le⟩
      have hle_sum := measure_union_le (μ := Δ) (Ioo 0 τ ×ˢ univ) ({τ} ×ˢ univ)
      rw [← hunion, hΔ_Ioo_τ, zero_add] at hle_sum
      exact hΔ_Ioc_τ.trans hle_sum
    have hIoo_sub : Ioo 0 τ ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 T ×ˢ univ :=
      Set.prod_mono (fun _ hx ↦ ⟨hx.1, hx.2.le.trans hτ_le_T⟩) Subset.rfl
    have hη_Ioo_eq_ν : η (Ioo 0 τ ×ˢ univ) = ν (Ioo 0 τ ×ˢ univ) := by
      have h1 : νT (Ioo 0 τ ×ˢ univ) = Δ (Ioo 0 τ ×ˢ univ) + ηT (Ioo 0 τ ×ˢ univ) := by
        simpa only [add_apply] using
          congrArg (fun ρ : Measure (ℝ × 𝒳) ↦ ρ (Ioo 0 τ ×ˢ univ)) hΔ_add.symm
      rw [hΔ_Ioo_τ, zero_add] at h1
      simpa only [ηT, νT, Measure.restrict_apply' hmeasT, inter_eq_left.mpr hIoo_sub] using h1.symm
    have hIoo_meas : MeasurableSet (Ioo 0 τ ×ˢ (univ : Set 𝒳)) :=
      measurableSet_Ioo.prod MeasurableSet.univ
    have hν_Ioo_fin : ν (Ioo 0 τ ×ˢ univ) < ⊤ :=
      (measure_mono hIoo_sub).trans_lt (hν_fin T)
    rw [hawkesThinnedMeasureCfg_apply m f μ hIoo_meas] at hη_Ioo_eq_ν
    have hki_fin (k : ℕ) : hawkesThinIter m f μ k (Ioo 0 τ ×ˢ univ) < ⊤ :=
      (hiter_le k _).trans_lt hν_Ioo_fin
    choose m_seq hm_seq using fun k ↦ (hiter_int k).exists_eq_natCast hIoo_meas (hki_fin k)
    obtain ⟨M_Ioo, hM_Ioo⟩ := exists_nat_ge (ν (Ioo 0 τ ×ˢ univ)).toReal
    have hm_bdd (k : ℕ) : m_seq k ≤ M_Ioo := by
      have h1 : ((m_seq k : ℕ) : ℝ≥0∞) ≤ ν (Ioo 0 τ ×ˢ univ) := by
        rw [← hm_seq k]; exact hiter_le k _
      have h2 : (m_seq k : ℝ) ≤ (ν (Ioo 0 τ ×ˢ univ)).toReal := by
        simpa using ENNReal.toReal_mono hν_Ioo_fin.ne h1
      exact_mod_cast h2.trans hM_Ioo
    have hm_mono : Monotone m_seq := fun i j hij ↦ by
      have h1 : ((m_seq i : ℕ) : ℝ≥0∞) ≤ (m_seq j : ℕ) := by
        rw [← hm_seq i, ← hm_seq j]; exact monotone_hawkesThinIter m f μ hij _
      exact_mod_cast h1
    obtain ⟨k₀, hk₀⟩ := nat_monotone_bdd_stabilizes hm_mono hm_bdd
    have hk₀_Ioo : hawkesThinIter m f μ k₀ (Ioo 0 τ ×ˢ univ) = ν (Ioo 0 τ ×ˢ univ) := by
      rw [← hη_Ioo_eq_ν]
      refine le_antisymm (le_iSup (fun i ↦ hawkesThinIter m f μ i (Ioo 0 τ ×ˢ univ)) k₀)
        (iSup_le fun k ↦ ?_)
      rw [hm_seq k, hm_seq k₀, ← hk₀ (max k k₀) (le_max_right k k₀)]
      exact_mod_cast hm_mono (le_max_left k k₀)
    have hk₀_rest : (hawkesThinIter m f μ k₀).restrict (Ioo 0 τ ×ˢ univ) =
        ν.restrict (Ioo 0 τ ×ˢ univ) :=
      restrict_eq_of_le_of_apply_eq (hiter_le k₀) hIoo_meas hν_Ioo_fin hk₀_Ioo
    have hint_eq : hawkesIntensityENN m f (hawkesThinIter m f μ k₀) τ =
        hawkesIntensityENN m f ν τ :=
      hawkesIntensityENN_eq_of_restrict_Ioo m f hk₀_rest
    have hsing_meas : MeasurableSet ({τ} ×ˢ (univ : Set 𝒳)) :=
      (measurableSet_singleton τ).prod MeasurableSet.univ
    have hk₁_sing : hawkesThinIter m f μ (k₀ + 1) ({τ} ×ˢ univ) = ν ({τ} ×ˢ univ) := by
      change hawkesThinStep m f (truncCfg μ) (hawkesThinIter m f μ k₀) ({τ} ×ˢ univ) = _
      rw [hawkesThinStep_truncCfg_eq_of_locallyFinite m f hμ_fin, hawkesThinStep,
        Measure.map_apply hproj hsing_meas, Measure.restrict_apply (hproj hsing_meas),
        hfix, Measure.map_apply hproj hsing_meas, Measure.restrict_apply (hproj hsing_meas)]
      congr 1
      ext p
      simp only [proj, mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_univ,
        and_true, hawkesAcceptSet, mem_ofPred_eq]
      refine ⟨fun ⟨hpτ, hp0, hpz0, hpz⟩ ↦ ⟨hpτ, hp0, hpz0, ?_⟩,
        fun ⟨hpτ, hp0, hpz0, hpz⟩ ↦ ⟨hpτ, hp0, hpz0, ?_⟩⟩
      · rw [hpτ, ← hint_eq]
        exact hpτ ▸ hpz
      · rw [hpτ, hint_eq]
        exact hpτ ▸ hpz
    have hsing_sub : {τ} ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 T ×ˢ univ :=
      Set.prod_mono (singleton_subset_iff.mpr ⟨hτ_pos, hτ_le_T⟩) Subset.rfl
    have hη_sing_ge : νT ({τ} ×ˢ univ) ≤ ηT ({τ} ×ˢ univ) := by
      simp only [ηT, νT, Measure.restrict_apply' hmeasT, inter_eq_left.mpr hsing_sub]
      rw [← hk₁_sing]
      exact hawkesThinIter_le_hawkesThinnedMeasureCfg m f μ (k₀ + 1) ({τ} ×ˢ univ)
    have hΔ_sing_zero : Δ ({τ} ×ˢ univ) = 0 := by
      have heq1 : Δ ({τ} ×ˢ univ) + ηT ({τ} ×ˢ univ) = νT ({τ} ×ˢ univ) := by
        simpa only [add_apply] using
          congrArg (fun ρ : Measure (ℝ × 𝒳) ↦ ρ ({τ} ×ˢ univ)) hΔ_add
      have heq2 := le_antisymm (hηT_le ({τ} ×ˢ univ)) hη_sing_ge
      rw [heq2] at heq1
      exact WithTop.add_right_cancel (measure_ne_top νT _) (heq1.trans (zero_add _).symm)
    rw [hΔ_sing_zero] at hΔ_sing
    exact not_le_of_gt zero_lt_one hΔ_sing
  ext E hE
  have hIoi_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set 𝒳)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hcover : (⋃ N : ℕ, E ∩ (Ioc 0 (N : ℝ) ×ˢ univ)) = E ∩ (Ioi 0 ×ˢ univ) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_Ioc, mem_Ioi, mem_univ, and_true]
    refine ⟨fun ⟨N, hpE, hp0, _⟩ ↦ ⟨hpE, hp0⟩, fun ⟨hpE, hp0⟩ ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge p.1
    exact ⟨N, hpE, hp0, hN⟩
  have hmono_E (ρ : Measure (ℝ × 𝒳)) : Monotone (fun N : ℕ ↦ E ∩ (Ioc 0 (N : ℝ) ×ˢ univ)) :=
    fun i j hij ↦ inter_subset_inter_right E
      (Set.prod_mono (Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)) Subset.rfl)
  have hpart_Ioi : η (E ∩ (Ioi 0 ×ˢ univ)) = ν (E ∩ (Ioi 0 ×ˢ univ)) := by
    rw [← hcover, (hmono_E η).measure_iUnion, (hmono_E ν).measure_iUnion]
    refine iSup_congr fun N ↦ ?_
    have hN := congrArg (fun ρ : Measure (ℝ × 𝒳) ↦ ρ E) (hrestrict_Ioc (N : ℝ))
    simpa only [Measure.restrict_apply hE] using hN
  have hpart_compl : η (E ∩ (Ioi 0 ×ˢ univ)ᶜ) = ν (E ∩ (Ioi 0 ×ˢ univ)ᶜ) := by
    have hν0 : ν (E ∩ (Ioi 0 ×ˢ univ)ᶜ) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans_eq hν_compl) zero_le
    have hη0 : η (E ∩ (Ioi 0 ×ˢ univ)ᶜ) = 0 :=
      le_antisymm ((hη_le _).trans_eq hν0) zero_le
    rw [hη0, hν0]
  have hdisj : Disjoint (E ∩ (Ioi 0 ×ˢ univ)) (E ∩ (Ioi 0 ×ˢ univ)ᶜ) :=
    disjoint_compl_right.mono inf_le_right inf_le_right
  rw [← inter_union_compl E (Ioi 0 ×ˢ univ),
    measure_union hdisj (hE.inter hIoi_meas.compl),
    measure_union hdisj (hE.inter hIoi_meas.compl),
    hpart_Ioi, hpart_compl]

end ConfigThinning

end Papers.arxiv_2510_24293
