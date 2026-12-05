module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.BasicExtra
public import Papers.arxiv_2505_17877.WienerKhinchin

import PaperLib.InformationTheory.Entropy.AdditiveNoise
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Shannon Rate-Distortion and Entropy-Power Lower Bounds on Cancellation Error

This module formalizes the information-theoretic definitions, shear equivalence bridge, and
Equations (3)–(5) (Shannon rate-distortion lower bound and entropy-power bounds) of
`arXiv:2505.17877v1` Section 4 (lines 161–205) under standard Lean axioms, instantiating
`quadRateDistortion` via canonical `InformationTheory.RateDistortion.rateDistortion`.

## Main declarations

- `disturbanceEntropy`, `disturbanceEntropyReal`, `cancellationMutualInfo`,
  `cancellationMutualInfoReal`, `mutualInfoRatio`: marginal differential entropy $H(d(n))$, mutual
  information $I(y(n); d(n))$, and normalized ratio $\alpha = I(y(n); d(n)) / H(d(n))$.
- `shearEquiv`, `map_shearEquiv_volume_prod`,
  `relDiffEntropy_volume_prod_snd_eq_diffEntropy_sub_mutualInfo`,
  `disturbanceEntropy_sub_cancellationMutualInfo_eq`,
  `disturbanceEntropy_sub_cancellationMutualInfo_le_residualError`: shear equivalence
  $(x, y) \mapsto (x - f(y), y)$ and identity $H(d(n)) - I(y(n); d(n)) = H(e(n)) - I(y(n); e(n))$.
- `quadRateDistortion`, `quadRateDistortionReal`, `quadRateDistortion_le_cancellationMutualInfo`,
  `shannon_lower_bound_quadRateDistortion_ennreal`, `shannon_lower_bound_quadRateDistortion`,
  `shannon_lower_bound_ereal`, `shannon_rate_distortion_lower_bound`,
  `shannon_exp_error_power_lower_bound`, `shannon_exp_processPower_lower_bound`,
  `shannon_linear_two_mul_error_power_lower_bound`: Equations (3)–(5) rate-distortion and
  entropy-power lower bounds.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. Differential Entropy, Mutual Information, and Normalized Information Ratio -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Marginal differential entropy $H(d(n)) \in [-\infty, +\infty]$ of $d$ at time $n$. -/
@[expose] noncomputable def disturbanceEntropy (d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) : EReal :=
  InformationTheory.diffEntropy (μ.map (d n))

lemma disturbanceEntropy_def (d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    disturbanceEntropy d μ = fun n ↦ InformationTheory.diffEntropy (μ.map (d n)) := rfl
@[simp, grind =]
lemma disturbanceEntropy_apply (d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    disturbanceEntropy d μ n = InformationTheory.diffEntropy (μ.map (d n)) := rfl

/-- Real-valued marginal differential entropy $H(d(n)) \in \mathbb{R}$ of $d$ at time $n$. -/
@[expose] noncomputable def disturbanceEntropyReal (d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) : ℝ :=
  (disturbanceEntropy d μ n).toReal

lemma disturbanceEntropyReal_def (d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    disturbanceEntropyReal d μ = fun n ↦ (disturbanceEntropy d μ n).toReal := rfl
@[simp, grind =]
lemma disturbanceEntropyReal_apply (d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    disturbanceEntropyReal d μ n = (disturbanceEntropy d μ n).toReal := rfl

/-- Mutual information $I(y(n); d(n)) \in [0, \infty]$ between $y(n)$ and $d(n)$. -/
@[expose] noncomputable def cancellationMutualInfo (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    ℝ≥0∞ :=
  InformationTheory.mutualInfoRV (y n) (d n) μ

lemma cancellationMutualInfo_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    cancellationMutualInfo y d μ = fun n ↦ InformationTheory.mutualInfoRV (y n) (d n) μ := rfl
@[simp, grind =]
lemma cancellationMutualInfo_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    cancellationMutualInfo y d μ n = InformationTheory.mutualInfoRV (y n) (d n) μ := rfl

/-- Real-valued mutual information $I(y(n); d(n)) \in [0, \infty)$ between $y(n)$ and $d(n)$. -/
@[expose] noncomputable def cancellationMutualInfoReal (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    ℝ :=
  (cancellationMutualInfo y d μ n).toReal

lemma cancellationMutualInfoReal_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    cancellationMutualInfoReal y d μ = fun n ↦ (cancellationMutualInfo y d μ n).toReal := rfl
@[simp, grind =]
lemma cancellationMutualInfoReal_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    cancellationMutualInfoReal y d μ n = (cancellationMutualInfo y d μ n).toReal := rfl

/-- Real-valued mutual information $I(y(n); d(n))$ is always nonnegative. -/
theorem cancellationMutualInfoReal_nonneg (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    0 ≤ cancellationMutualInfoReal y d μ n := ENNReal.toReal_nonneg

/-- Symmetry of mutual information $I(y(n); d(n)) = I(d(n); y(n))$ at time $n$. -/
theorem cancellationMutualInfo_comm {y d : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℤ} (hy : AEMeasurable (y n) μ) (hd : AEMeasurable (d n) μ) :
    cancellationMutualInfo y d μ n = cancellationMutualInfo d y μ n :=
  InformationTheory.mutualInfoRV_comm hy hd

/-- Symmetry of real-valued mutual information $I(y(n); d(n)) = I(d(n); y(n))$ at time $n$. -/
theorem cancellationMutualInfoReal_comm {y d : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℤ} (hy : AEMeasurable (y n) μ) (hd : AEMeasurable (d n) μ) :
    cancellationMutualInfoReal y d μ n = cancellationMutualInfoReal d y μ n := by
  rw [cancellationMutualInfoReal_apply, cancellationMutualInfo_comm hy hd,
    cancellationMutualInfoReal_apply]

/-- $I(y(n); d(n)) = 0$ if and only if $y(n)$ and $d(n)$ are independent under $\mu$. -/
theorem cancellationMutualInfo_eq_zero_iff_indepFun {y d : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℤ} (hy : AEMeasurable (y n) μ) (hd : AEMeasurable (d n) μ) :
    cancellationMutualInfo y d μ n = 0 ↔ y n ⟂ᵢ[μ] d n :=
  InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hy hd

/-- If $y(n)$ and $d(n)$ are independent under $\mu$, $I(y(n); d(n))_{\mathbb{R}} = 0$. -/
theorem cancellationMutualInfoReal_eq_zero_of_indepFun {y d : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℤ} (hy : AEMeasurable (y n) μ) (hd : AEMeasurable (d n) μ)
    (hind : y n ⟂ᵢ[μ] d n) : cancellationMutualInfoReal y d μ n = 0 := by
  rw [cancellationMutualInfoReal_apply,
    (cancellationMutualInfo_eq_zero_iff_indepFun hy hd).mpr hind, ENNReal.toReal_zero]

/-- Normalized mutual information ratio $\alpha = I(y(n); d(n)) / H(d(n))$ at time $n$. -/
@[expose] noncomputable def mutualInfoRatio (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) : ℝ :=
  cancellationMutualInfoReal y d μ n / disturbanceEntropyReal d μ n

lemma mutualInfoRatio_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    mutualInfoRatio y d μ =
      fun n ↦ cancellationMutualInfoReal y d μ n / disturbanceEntropyReal d μ n := rfl
@[simp, grind =]
lemma mutualInfoRatio_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    mutualInfoRatio y d μ n =
      cancellationMutualInfoReal y d μ n / disturbanceEntropyReal d μ n := rfl

/-- When $H(d(n)) \ge 0$, the normalized mutual information ratio $\alpha$ is nonnegative. -/
theorem mutualInfoRatio_nonneg {y d : ℤ → Ω → ℝ} {μ : Measure Ω} {n : ℤ}
    (hH : 0 ≤ disturbanceEntropyReal d μ n) : 0 ≤ mutualInfoRatio y d μ n :=
  div_nonneg (cancellationMutualInfoReal_nonneg y d μ n) hH

/-- When $H(d(n)) > 0$ and $I(y(n); d(n)) \le H(d(n))$, $\alpha \in [0, 1]$. -/
theorem mutualInfoRatio_mem_Icc {y d : ℤ → Ω → ℝ} {μ : Measure Ω} {n : ℤ}
    (hH : 0 < disturbanceEntropyReal d μ n)
    (hle : cancellationMutualInfoReal y d μ n ≤ disturbanceEntropyReal d μ n) :
    mutualInfoRatio y d μ n ∈ Set.Icc 0 1 :=
  ⟨mutualInfoRatio_nonneg hH.le, (div_le_one hH).mpr hle⟩

end Definitions

/-! ### 2. Measure-Preserving Shear Equivalence and Exact Entropy–Information Bridge -/

section ShearEntropyBridge

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

/-- Shear measurable equivalence $(x, y) \mapsto (x - f(y), y)$ on $\mathbb{R} \times \beta$
associated to a measurable cancellation mapping $f : \beta \to \mathbb{R}$. -/
@[expose] def shearEquiv (f : β → ℝ) (hf : Measurable f) : ℝ × β ≃ᵐ ℝ × β where
  toFun p := (p.1 - f p.2, p.2)
  invFun p := (p.1 + f p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (measurable_fst.sub (hf.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd

@[simp, grind =]
lemma shearEquiv_apply (f : β → ℝ) (hf : Measurable f) (p : ℝ × β) :
    shearEquiv f hf p = (p.1 - f p.2, p.2) := rfl
@[simp, grind =]
lemma shearEquiv_symm_apply (f : β → ℝ) (hf : Measurable f) (p : ℝ × β) :
    (shearEquiv f hf).symm p = (p.1 + f p.2, p.2) := rfl
@[simp]
lemma snd_comp_shearEquiv (f : β → ℝ) (hf : Measurable f) :
    Prod.snd ∘ shearEquiv f hf = Prod.snd := rfl

/-- The shear equivalence $(x, y) \mapsto (x - f(y), y)$ preserves $\mathrm{volume} \otimes \nu$
for any $\sigma$-finite measure $\nu$ on $\beta$. -/
theorem map_shearEquiv_volume_prod (ν : Measure β) [SigmaFinite ν] (f : β → ℝ)
    (hf : Measurable f) :
    ((volume : Measure ℝ).prod ν).map (shearEquiv f hf) = (volume : Measure ℝ).prod ν := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (shearEquiv f hf).measurable (hs.prod ht),
    Measure.prod_apply_symm ((shearEquiv f hf).measurable (hs.prod ht))]
  have hfiber : ∀ y : β,
      (volume : Measure ℝ) ((fun x : ℝ ↦ (x, y)) ⁻¹' (shearEquiv f hf ⁻¹' (s ×ˢ t))) =
        t.indicator (fun _ ↦ (volume : Measure ℝ) s) y := fun y ↦ by
    by_cases hy : y ∈ t
    · rw [Set.indicator_of_mem hy,
        show (fun x : ℝ ↦ (x, y)) ⁻¹' (shearEquiv f hf ⁻¹' (s ×ˢ t)) =
          (fun x : ℝ ↦ x + -f y) ⁻¹' s from by ext x; simp [hy, sub_eq_add_neg],
        ← Measure.map_apply (measurable_add_const (-f y)) hs, map_add_right_eq_self volume (-f y)]
    · rw [Set.indicator_of_notMem hy,
        show (fun x : ℝ ↦ (x, y)) ⁻¹' (shearEquiv f hf ⁻¹' (s ×ˢ t)) = ∅ from by ext x; simp [hy]]
      simp
  simp_rw [hfiber]
  rw [MeasureTheory.lintegral_indicator ht, MeasureTheory.lintegral_const,
    Measure.restrict_apply_univ]

/-- Invariance of `InformationTheory.relDiffEntropy` under any measurable equivalence. -/
theorem relDiffEntropy_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] (e : X ≃ᵐ Y) :
    InformationTheory.relDiffEntropy (m.map e) (μ.map e) =
      InformationTheory.relDiffEntropy m μ :=
  InformationTheory.relDiffEntropy_map_measurableEmbedding e.measurableEmbedding

/-- Invariance of relative differential entropy against $\mathrm{volume} \otimes \rho_2$ under
the shear equivalence $(x, y) \mapsto (x - f(y), y)$. -/
theorem relDiffEntropy_volume_prod_snd_map_shearEquiv (ρ : Measure (ℝ × β))
    [IsProbabilityMeasure ρ] (f : β → ℝ) (hf : Measurable f) :
    InformationTheory.relDiffEntropy
        ((volume : Measure ℝ).prod (ρ.map (shearEquiv f hf)).snd) (ρ.map (shearEquiv f hf)) =
      InformationTheory.relDiffEntropy ((volume : Measure ℝ).prod ρ.snd) ρ := by
  rw [show (ρ.map (shearEquiv f hf)).snd = ρ.snd from by
    rw [Measure.snd, Measure.map_map measurable_snd (shearEquiv f hf).measurable,
      snd_comp_shearEquiv, ← Measure.snd]]
  nth_rw 1 [← map_shearEquiv_volume_prod ρ.snd f hf]
  exact relDiffEntropy_map_measurableEquiv (shearEquiv f hf)

private lemma tilted_volume_prod_eq_gaussianReal_prod (ν : Measure β) [IsProbabilityMeasure ν] :
    Integrable (fun p : ℝ × β ↦ Real.exp (-p.1 ^ 2 / 2)) ((volume : Measure ℝ).prod ν) ∧
      (∫ p : ℝ × β, Real.exp (-p.1 ^ 2 / 2) ∂((volume : Measure ℝ).prod ν)) =
        Real.sqrt (2 * Real.pi) ∧
      ((volume : Measure ℝ).prod ν).tilted (fun p : ℝ × β ↦ -p.1 ^ 2 / 2) =
        (gaussianReal 0 1).prod ν := by
  have hpdf (x : ℝ) :
      gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    simp [gaussianPDFReal]
  have hint_pdf : Integrable (gaussianPDFReal 0 1) volume := by
    simpa using (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := (1 : ℝ≥0)) one_ne_zero).mp (integrable_const (1 : ℝ))
  have hexp_1d : (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) =
      fun x ↦ Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 x := funext fun x ↦ by
    rw [hpdf x, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  have hZ_1d : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    rw [hexp_1d, integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  have hZ : (∫ p : ℝ × β, Real.exp (-p.1 ^ 2 / 2) ∂((volume : Measure ℝ).prod ν)) =
      Real.sqrt (2 * Real.pi) := by
    rw [show (fun p : ℝ × β ↦ Real.exp (-p.1 ^ 2 / 2)) =
        fun p : ℝ × β ↦ Real.exp (-p.1 ^ 2 / 2) * (1 : ℝ) from funext fun _ ↦ by ring,
      integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) (g := fun _ : β ↦ (1 : ℝ)),
      hZ_1d, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one]
  refine ⟨(hexp_1d ▸ hint_pdf.const_mul _).comp_fst ν, hZ, ?_⟩
  have hwd : (gaussianReal 0 1).prod ν =
      ((volume : Measure ℝ).prod ν).withDensity (fun p : ℝ × β ↦ gaussianPDF 0 1 p.1 * 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    conv_lhs => rw [← withDensity_one (μ := ν)]
    exact prod_withDensity (measurable_gaussianPDF 0 1) measurable_const
  rw [hwd]
  change ((volume : Measure ℝ).prod ν).withDensity
    (fun p : ℝ × β ↦ ENNReal.ofReal (Real.exp (-p.1 ^ 2 / 2) /
      ∫ p : ℝ × β, Real.exp (-p.1 ^ 2 / 2) ∂((volume : Measure ℝ).prod ν))) = _
  rw [hZ]
  exact withDensity_congr_ae (ae_of_all _ fun p ↦ by
    dsimp only; rw [mul_one, gaussianPDF, hpdf p.1, div_eq_inv_mul])

/-- **Exact relative differential-entropy / mutual-information bridge on
$\mathbb{R} \times \beta$.**
For any probability measure $\rho$ on $\mathbb{R} \times \beta$ whose first marginal $\rho_1$ has
finite second moment, $h_{\mathrm{volume} \otimes \rho_2}(\rho) = h(\rho_1) - I(\rho)$. -/
theorem relDiffEntropy_volume_prod_snd_eq_diffEntropy_sub_mutualInfo (ρ : Measure (ℝ × β))
    [IsProbabilityMeasure ρ] (h2 : MemLp id 2 ρ.fst) :
    InformationTheory.relDiffEntropy ((volume : Measure ℝ).prod ρ.snd) ρ =
      InformationTheory.diffEntropy ρ.fst - (InformationTheory.mutualInfo ρ : EReal) := by
  let m : Measure (ℝ × β) := (volume : Measure ℝ).prod ρ.snd
  have hm_ne : NeZero m := ⟨fun h0 ↦ by
    have huniv : m Set.univ = 0 := by simp [h0]
    rw [← Set.univ_prod_univ, Measure.prod_prod, Real.volume_univ, measure_univ,
      ENNReal.top_mul one_ne_zero] at huniv
    exact ENNReal.top_ne_zero huniv⟩
  obtain ⟨hf_exp, hZ, htilt⟩ := tilted_volume_prod_eq_gaussianReal_prod ρ.snd
  have hsq_fst : Integrable (fun x : ℝ ↦ x ^ 2) ρ.fst := h2.integrable_sq
  have hf_ρ : Integrable (fun p : ℝ × β ↦ -p.1 ^ 2 / 2) ρ :=
    ((integrable_map_measure hsq_fst.1 measurable_fst.aemeasurable).mp hsq_fst).neg.div_const 2
  have hint_eq : (∫ p : ℝ × β, (-p.1 ^ 2 / 2) ∂ρ) = -(2⁻¹ * ∫ x : ℝ, x ^ 2 ∂ρ.fst) := by
    have hmap : ∫ x : ℝ, x ^ 2 ∂ρ.fst = ∫ p : ℝ × β, p.1 ^ 2 ∂ρ :=
      integral_map measurable_fst.aemeasurable hsq_fst.1
    rw [hmap, show (fun p : ℝ × β ↦ -p.1 ^ 2 / 2) = fun p ↦ -(2⁻¹ * p.1 ^ 2) by ext; ring,
      integral_neg, integral_const_mul]
  have hbridge1 := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m) (μ := ρ) hf_exp hf_ρ
  rw [htilt, hZ, Real.log_sqrt (by positivity), div_eq_inv_mul, hint_eq, probReal_univ, one_mul,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right, sub_eq_add_neg,
    ← EReal.coe_neg, neg_neg, add_assoc, ← EReal.coe_add] at hbridge1
  have hbridge2 : (klDiv ρ ((gaussianReal 0 1).prod ρ.snd) : EReal) =
      (InformationTheory.mutualInfo ρ : EReal) - InformationTheory.diffEntropy ρ.fst +
        ((2⁻¹ * ∫ x : ℝ, x ^ 2 ∂ρ.fst + 2⁻¹ * Real.log (2 * Real.pi) : ℝ) : EReal) := by
    rw [InformationTheory.klDiv_prod_snd_eq_mutualInfo_add ρ (gaussianReal 0 1),
      EReal.coe_ennreal_add, InformationTheory.klDiv_gaussianReal_eq_neg_diffEntropy_add h2 0
        (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    simp only [sub_zero, NNReal.coe_one, mul_one, ← add_assoc]; rfl
  rw [hbridge2] at hbridge1
  have hcancel := congrArg (fun z : EReal ↦
    z - ((2⁻¹ * ∫ x : ℝ, x ^ 2 ∂ρ.fst + 2⁻¹ * Real.log (2 * Real.pi) : ℝ) : EReal)) hbridge1
  rw [EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at hcancel
  have hneg := congrArg Neg.neg hcancel.symm
  rwa [← InformationTheory.relDiffEntropy_def,
    EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _))
      (Or.inr (InformationTheory.diffEntropy_ne_top_of_memLp_two h2)),
    add_comm, ← sub_eq_add_neg] at hneg

/-- **Exact Cancellation Entropy–Information Identity.**
For measurable $d(n), y(n), f$ with $d(n)$ and $e(n) = d(n) - f(y(n))$ in $L^2(\mu)$,
$H(d(n)) - I(y(n); d(n)) = H(e(n)) - I(y(n); e(n))$. -/
theorem disturbanceEntropy_sub_cancellationMutualInfo_eq {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ}
    (hd : Measurable (d n)) (hy : Measurable (y n)) (hf : Measurable f)
    (hd2 : MemLp (d n) 2 μ) (he2 : MemLp (residualError d y f n) 2 μ) :
    disturbanceEntropy d μ n - (cancellationMutualInfo y d μ n : EReal) =
      disturbanceEntropy (residualError d y f) μ n -
        (cancellationMutualInfo y (residualError d y f) μ n : EReal) := by
  have hme : Measurable (residualError d y f n) := hd.sub (hf.comp hy)
  let ρ : Measure (ℝ × ℝ) := μ.map (fun ω ↦ (d n ω, y n ω))
  let ρe : Measure (ℝ × ℝ) := μ.map (fun ω ↦ (residualError d y f n ω, y n ω))
  have hρ_map : ρ.map (shearEquiv f hf) = ρe := by
    dsimp only [ρ, ρe]; rw [Measure.map_map (shearEquiv f hf).measurable (hd.prodMk hy)]; rfl
  have hρ_fst : ρ.fst = μ.map (d n) := by
    rw [Measure.fst, Measure.map_map measurable_fst (hd.prodMk hy)]; rfl
  have hρe_fst : ρe.fst = μ.map (residualError d y f n) := by
    rw [Measure.fst, Measure.map_map measurable_fst (hme.prodMk hy)]; rfl
  have hρ_2 : MemLp id 2 ρ.fst :=
    hρ_fst ▸ (memLp_map_measure_iff aestronglyMeasurable_id hd.aemeasurable).mpr hd2
  have hρe_2 : MemLp id 2 ρe.fst :=
    hρe_fst ▸ (memLp_map_measure_iff aestronglyMeasurable_id hme.aemeasurable).mpr he2
  have hinv := relDiffEntropy_volume_prod_snd_map_shearEquiv ρ f hf
  rw [hρ_map, relDiffEntropy_volume_prod_snd_eq_diffEntropy_sub_mutualInfo ρ hρ_2,
    relDiffEntropy_volume_prod_snd_eq_diffEntropy_sub_mutualInfo ρe hρe_2, hρ_fst, hρe_fst] at hinv
  have hmi_d : InformationTheory.mutualInfo ρ = cancellationMutualInfo y d μ n := by
    rw [cancellationMutualInfo_comm hy.aemeasurable hd.aemeasurable, cancellationMutualInfo_apply,
      InformationTheory.mutualInfoRV_def]
  have hmi_e : InformationTheory.mutualInfo ρe =
      cancellationMutualInfo y (residualError d y f) μ n := by
    rw [cancellationMutualInfo_comm hy.aemeasurable hme.aemeasurable, cancellationMutualInfo_apply,
      InformationTheory.mutualInfoRV_def]
  rwa [hmi_d, hmi_e, eq_comm] at hinv

/-- **Cancellation Entropy Reduction Inequality**: $H(d(n)) - I(y(n); d(n)) \le H(e(n))$. -/
theorem disturbanceEntropy_sub_cancellationMutualInfo_le_residualError {d y : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ}
    (hd : Measurable (d n)) (hy : Measurable (y n)) (hf : Measurable f)
    (hd2 : MemLp (d n) 2 μ) (he2 : MemLp (residualError d y f n) 2 μ) :
    disturbanceEntropy d μ n - (cancellationMutualInfo y d μ n : EReal) ≤
      disturbanceEntropy (residualError d y f) μ n := by
  rw [disturbanceEntropy_sub_cancellationMutualInfo_eq hd hy hf hd2 he2]
  exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

end ShearEntropyBridge

/-! ### 3. Shannon Rate-Distortion Lower Bound & Entropy-Power Lower Bound (Equations 3–5) -/

section ShannonLowerBound

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma variance_id_map_le_integral_sq {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Measurable X) (hX2 : MemLp X 2 μ) :
    Var[id; μ.map X] ≤ ∫ ω, (X ω) ^ 2 ∂μ := by
  have hid2 : MemLp id 2 (μ.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX2
  rw [variance_eq_sub hid2, integral_map hX.aemeasurable (aestronglyMeasurable_id.pow 2)]
  simp only [Pi.pow_apply, id_eq]; linarith [sq_nonneg (∫ x : ℝ, x ∂(μ.map X))]

/-- **Gaussian maximum-entropy upper bound on disturbance/error differential entropy.** -/
theorem disturbanceEntropy_le_of_integral_sq_pos {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℤ} (hv : Measurable (v n)) (hv2 : MemLp (v n) 2 μ)
    (hpos : 0 < ∫ ω, (v n ω) ^ 2 ∂μ) :
    disturbanceEntropy v μ n ≤
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ∫ ω, (v n ω) ^ 2 ∂μ) : ℝ) : EReal) :=
  InformationTheory.diffEntropy_le_of_variance_le
    ((memLp_map_measure_iff aestronglyMeasurable_id hv.aemeasurable).mpr hv2) hpos
    (variance_id_map_le_integral_sq hv hv2)

/-- **Shannon Rate-Distortion Lower Bound in `EReal` (Equations 3–4).** -/
theorem shannon_lower_bound_ereal {d y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {n : ℤ} (hd : Measurable (d n)) (hy : Measurable (y n)) (hf : Measurable f)
    (hd2 : MemLp (d n) 2 μ) (he2 : MemLp (residualError d y f n) 2 μ)
    (hD : 0 < ∫ ω, (residualError d y f n ω) ^ 2 ∂μ) :
    disturbanceEntropy d μ n - (cancellationMutualInfo y d μ n : EReal) ≤
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
        ∫ ω, (residualError d y f n ω) ^ 2 ∂μ) : ℝ) : EReal) :=
  (disturbanceEntropy_sub_cancellationMutualInfo_le_residualError hd hy hf hd2 he2).trans
    (disturbanceEntropy_le_of_integral_sq_pos (hd.sub (hf.comp hy)) he2 hD)

private lemma disturbanceEntropy_ne_top_of_memLp {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℤ} (hv : Measurable (v n)) (hv2 : MemLp (v n) 2 μ) :
    disturbanceEntropy v μ n ≠ ⊤ :=
  InformationTheory.diffEntropy_ne_top_of_memLp_two
    ((memLp_map_measure_iff aestronglyMeasurable_id hv.aemeasurable).mpr hv2)

private lemma coe_disturbanceEntropyReal_sub_cancellationMutualInfoReal {d y : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℤ} (hd : Measurable (d n))
    (hd2 : MemLp (d n) 2 μ) (hH_bot : disturbanceEntropy d μ n ≠ ⊥)
    (hI_top : cancellationMutualInfo y d μ n ≠ ⊤) :
    ((disturbanceEntropyReal d μ n - cancellationMutualInfoReal y d μ n : ℝ) : EReal) =
      disturbanceEntropy d μ n - (cancellationMutualInfo y d μ n : EReal) := by
  rw [EReal.coe_sub, disturbanceEntropyReal_apply, cancellationMutualInfoReal_apply,
    EReal.coe_toReal (disturbanceEntropy_ne_top_of_memLp hd hd2) hH_bot,
    EReal.coe_ennreal_toReal hI_top]

private lemma expectedDistortion_sub_sq_eq_ofReal {ρ : Measure (ℝ × ℝ)}
    (hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ρ) :
    InformationTheory.RateDistortion.expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) ρ =
      ENNReal.ofReal (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂ρ) := by
  have hto := InformationTheory.RateDistortion.toReal_expectedDistortion_of_integrable
    (fun _ _ ↦ sq_nonneg _) hint
  have hne_top :
      InformationTheory.RateDistortion.expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) ρ ≠ ⊤ := by
    rw [InformationTheory.RateDistortion.expectedDistortion_def]
    exact ne_top_of_lt ((lintegral_mono fun p ↦ by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]).trans_lt hint.2)
  rw [← ENNReal.ofReal_toReal hne_top, hto]

private lemma integrable_sub_sq_of_expectedDistortion_lt_top {ρ : Measure (ℝ × ℝ)}
    (hlt : InformationTheory.RateDistortion.expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) ρ < ⊤) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ρ := by
  refine ⟨((continuous_fst.sub continuous_snd).pow 2).aestronglyMeasurable, ?_⟩
  rw [InformationTheory.RateDistortion.expectedDistortion_def] at hlt
  exact (lintegral_mono fun p ↦ by rw [Real.eNorm_eq_ofReal (sq_nonneg _)]).trans_lt hlt

/-- Continuous squared-error rate-distortion function $R(\nu, D)$ instantiated via
`InformationTheory.RateDistortion.rateDistortion`. -/
noncomputable abbrev quadRateDistortion (ν : Measure ℝ) (D : ℝ) : ℝ≥0∞ :=
  InformationTheory.RateDistortion.rateDistortion ν (fun x y : ℝ ↦ (x - y) ^ 2) D

/-- Equivalence between `quadRateDistortion ν D` (`D ≥ 0`) and the Bochner-integral coupling
infimum over couplings with integrable squared distortion. -/
lemma quadRateDistortion_def (ν : Measure ℝ) (D : ℝ) (hD : 0 ≤ D) :
    quadRateDistortion ν D =
      ⨅ (ρ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure ρ) (_ : ρ.fst = ν)
        (_ : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ρ)
        (_ : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂ρ ≤ D),
        InformationTheory.mutualInfo ρ := by
  rw [quadRateDistortion, InformationTheory.RateDistortion.rateDistortion_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ρ ↦ le_iInf fun hprob ↦ le_iInf fun hfst ↦ le_iInf fun hint ↦
        le_iInf fun hdist ↦ ?_
    have hexp : InformationTheory.RateDistortion.expectedDistortion
        (fun x y : ℝ ↦ (x - y) ^ 2) ρ ≤ ENNReal.ofReal D := by
      rw [expectedDistortion_sub_sq_eq_ofReal hint]; exact ENNReal.ofReal_le_ofReal hdist
    exact iInf_le_of_le ρ <| iInf_le_of_le hprob <| iInf_le_of_le hfst <| iInf_le _ hexp
  · refine le_iInf fun ρ ↦ le_iInf fun hprob ↦ le_iInf fun hfst ↦ le_iInf fun hexp ↦ ?_
    have hint :=
      integrable_sub_sq_of_expectedDistortion_lt_top (lt_of_le_of_lt hexp ENNReal.ofReal_lt_top)
    have hdist : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂ρ ≤ D := by
      rw [← InformationTheory.RateDistortion.toReal_expectedDistortion_of_integrable
        (fun _ _ ↦ sq_nonneg _) hint]
      exact ENNReal.toReal_le_of_le_ofReal hD hexp
    exact iInf_le_of_le ρ <| iInf_le_of_le hprob <| iInf_le_of_le hfst <|
      iInf_le_of_le hint <| iInf_le _ hdist

/-- Real-valued continuous squared-error rate-distortion function $R(\nu, D) \in [0, \infty)$. -/
@[expose] noncomputable def quadRateDistortionReal (ν : Measure ℝ) (D : ℝ) : ℝ :=
  (quadRateDistortion ν D).toReal
lemma quadRateDistortionReal_def (ν : Measure ℝ) (D : ℝ) :
    quadRateDistortionReal ν D = (quadRateDistortion ν D).toReal := rfl
@[simp, grind =]
lemma quadRateDistortionReal_apply (ν : Measure ℝ) (D : ℝ) :
    quadRateDistortionReal ν D = (quadRateDistortion ν D).toReal := rfl

/-- **Rate-Distortion Lower Bound on Mutual Information (Equation 3)**: $R(D) \le I(d(n); y(n))$. -/
theorem quadRateDistortion_le_cancellationMutualInfo {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ} (hd : Measurable (d n)) (hy : Measurable (y n))
    (hf : Measurable f) (he2 : MemLp (residualError d y f n) 2 μ) :
    quadRateDistortion (μ.map (d n)) (∫ ω, (residualError d y f n ω) ^ 2 ∂μ) ≤
      cancellationMutualInfo d y μ n := by
  have hg : Measurable (fun ω ↦ (d n ω, f (y n ω))) := hd.prodMk (hf.comp hy)
  let ρ : Measure (ℝ × ℝ) := μ.map (fun ω ↦ (d n ω, f (y n ω)))
  have hprob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfst : ρ.fst = μ.map (d n) := by
    rw [Measure.fst, Measure.map_map measurable_fst hg]; rfl
  have hsq_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) :=
    (continuous_fst.sub continuous_snd).pow 2
  have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ρ :=
    (integrable_map_measure hsq_cont.aestronglyMeasurable hg.aemeasurable).mpr he2.integrable_sq
  have hexp :
      InformationTheory.RateDistortion.expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) ρ ≤
        ENNReal.ofReal (∫ ω, (residualError d y f n ω) ^ 2 ∂μ) := by
    rw [expectedDistortion_sub_sq_eq_ofReal hint,
      integral_map hg.aemeasurable hsq_cont.aestronglyMeasurable]
    exact le_rfl
  have hdpi : InformationTheory.mutualInfo ρ ≤ cancellationMutualInfo d y μ n := by
    rw [show InformationTheory.mutualInfo ρ =
        InformationTheory.mutualInfoRV (id ∘ d n) (f ∘ y n) μ from by
      rw [InformationTheory.mutualInfoRV_def]; rfl, cancellationMutualInfo_apply]
    exact InformationTheory.mutualInfoRV_comp_le hd.aemeasurable hy.aemeasurable measurable_id hf
  exact (InformationTheory.RateDistortion.rateDistortion_le_of_coupling ρ hfst hexp).trans hdpi

/-- **Shannon Lower Bound on the Continuous Squared-Error Rate-Distortion Function in `ℝ≥0∞`
(Equation 4).** -/
theorem shannon_lower_bound_quadRateDistortion_ennreal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h2 : MemLp id 2 ν) (hH_bot : InformationTheory.diffEntropy ν ≠ ⊥) {D : ℝ} (hD : 0 < D) :
    ENNReal.ofReal ((InformationTheory.diffEntropy ν).toReal -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * D)) ≤
      quadRateDistortion ν D := by
  rw [quadRateDistortion, InformationTheory.RateDistortion.le_rateDistortion_iff]
  intro ρ hprob hfst hexp
  by_cases hI_top : InformationTheory.mutualInfo ρ = ⊤
  · rw [hI_top]; exact le_top
  · have hint :=
      integrable_sub_sq_of_expectedDistortion_lt_top (lt_of_le_of_lt hexp ENNReal.ofReal_lt_top)
    have hdist : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂ρ ≤ D := by
      rw [← InformationTheory.RateDistortion.toReal_expectedDistortion_of_integrable
        (fun _ _ ↦ sq_nonneg _) hint]
      exact ENNReal.toReal_le_of_le_ofReal hD.le hexp
    let e := shearEquiv (β := ℝ) id measurable_id
    let ρe : Measure (ℝ × ℝ) := ρ.map e
    have hρe_fst : ρe.fst = ρ.map (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]; rfl
    have hsub_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
    have hρe_2 : MemLp id 2 ρe.fst :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (by
        rw [hρe_fst]
        exact (integrable_map_measure (aestronglyMeasurable_id.pow 2)
          hsub_meas.aemeasurable).mpr hint)
    have hvar_le : Var[id; ρe.fst] ≤ D := by
      rw [variance_eq_sub hρe_2]
      have hsq_eq : ∫ x : ℝ, x ^ 2 ∂ρe.fst = ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂ρ := by
        rw [hρe_fst]
        exact integral_map hsub_meas.aemeasurable (aestronglyMeasurable_id.pow 2)
      simp only [Pi.pow_apply, id_eq]
      rw [hsq_eq]
      linarith [sq_nonneg (∫ x : ℝ, x ∂ρe.fst)]
    have hinv := relDiffEntropy_volume_prod_snd_map_shearEquiv ρ id measurable_id
    rw [relDiffEntropy_volume_prod_snd_eq_diffEntropy_sub_mutualInfo ρ (hfst ▸ h2),
      relDiffEntropy_volume_prod_snd_eq_diffEntropy_sub_mutualInfo ρe hρe_2, hfst] at hinv
    have hsub_le : InformationTheory.diffEntropy ν - (InformationTheory.mutualInfo ρ : EReal) ≤
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * D) : ℝ) : EReal) :=
      hinv ▸ (EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))).trans
        (InformationTheory.diffEntropy_le_of_variance_le hρe_2 hD hvar_le)
    have hcoe : (((InformationTheory.diffEntropy ν).toReal -
        (InformationTheory.mutualInfo ρ).toReal : ℝ) : EReal) =
        InformationTheory.diffEntropy ν - (InformationTheory.mutualInfo ρ : EReal) := by
      rw [EReal.coe_sub, EReal.coe_toReal (InformationTheory.diffEntropy_ne_top_of_memLp_two h2)
        hH_bot, EReal.coe_ennreal_toReal hI_top]
    rw [← hcoe, EReal.coe_le_coe_iff] at hsub_le
    rw [← ENNReal.ofReal_toReal hI_top]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Shannon Lower Bound on the Continuous Squared-Error Rate-Distortion Function in $\mathbb{R}$
(Equation 4).**
For any probability measure $\nu$ on $\mathbb{R}$ with finite second moment, $h(\nu) \ne -\infty$,
$D > 0$, and $R(\nu, D) < \infty$,
$h(\nu) - \frac{1}{2} \log(2\pi e D) \le R(\nu, D)$. -/
theorem shannon_lower_bound_quadRateDistortion {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h2 : MemLp id 2 ν) (hH_bot : InformationTheory.diffEntropy ν ≠ ⊥) {D : ℝ} (hD : 0 < D)
    (hR_top : quadRateDistortion ν D ≠ ⊤) :
    (InformationTheory.diffEntropy ν).toReal -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * D) ≤
      quadRateDistortionReal ν D := by
  have hle := shannon_lower_bound_quadRateDistortion_ennreal h2 hH_bot hD
  have hto := ENNReal.toReal_mono hR_top hle
  rw [quadRateDistortionReal_def]
  exact (le_max_left _ 0).trans (by simpa [ENNReal.toReal_ofReal'] using hto)

/-- **Shannon Rate-Distortion Lower Bound in $\mathbb{R}$ (Equations 3–4).** -/
theorem shannon_rate_distortion_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ} (hd : Measurable (d n)) (hy : Measurable (y n))
    (hf : Measurable f) (hd2 : MemLp (d n) 2 μ) (he2 : MemLp (residualError d y f n) 2 μ)
    (hH_bot : disturbanceEntropy d μ n ≠ ⊥) (hI_top : cancellationMutualInfo y d μ n ≠ ⊤)
    (hD : 0 < ∫ ω, (residualError d y f n ω) ^ 2 ∂μ) :
    disturbanceEntropyReal d μ n -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ∫ ω, (residualError d y f n ω) ^ 2 ∂μ) ≤
      cancellationMutualInfoReal y d μ n := by
  have h3 := quadRateDistortion_le_cancellationMutualInfo hd hy hf he2
  rw [cancellationMutualInfo_comm hd.aemeasurable hy.aemeasurable] at h3
  have hR_top : quadRateDistortion (μ.map (d n)) (∫ ω, (residualError d y f n ω) ^ 2 ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hI_top h3
  have hd_map2 : MemLp id 2 (μ.map (d n)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hd.aemeasurable).mpr hd2
  exact (shannon_lower_bound_quadRateDistortion hd_map2 hH_bot hD hR_top).trans
    (ENNReal.toReal_mono hI_top h3)

/-- Whenever $H(d(n)) \ne -\infty$ and $I(y(n); d(n)) < \infty$, $\mathbb{E}[e(n)^2] > 0$. -/
theorem residualError_integral_sq_pos_of_entropy_ne_bot {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ} (hd : Measurable (d n)) (hy : Measurable (y n))
    (hf : Measurable f) (hd2 : MemLp (d n) 2 μ) (he2 : MemLp (residualError d y f n) 2 μ)
    (hH_bot : disturbanceEntropy d μ n ≠ ⊥) (hI_top : cancellationMutualInfo y d μ n ≠ ⊤) :
    0 < ∫ ω, (residualError d y f n ω) ^ 2 ∂μ := by
  rcases (integral_nonneg fun _ ↦ sq_nonneg (residualError d y f n _)).eq_or_lt with hzero | hpos
  · have hme : Measurable (residualError d y f n) := hd.sub (hf.comp hy)
    have hid2 : MemLp id 2 (μ.map (residualError d y f n)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hme.aemeasurable).mpr he2
    have hvar0 : Var[id; μ.map (residualError d y f n)] = 0 :=
      le_antisymm ((variance_id_map_le_integral_sq hme he2).trans hzero.symm.le)
        (variance_nonneg _ _)
    have hbot : disturbanceEntropy (residualError d y f) μ n = ⊥ :=
      InformationTheory.diffEntropy_of_variance_id_eq_zero hid2 hvar0
    have hle := disturbanceEntropy_sub_cancellationMutualInfo_le_residualError hd hy hf hd2 he2
    rw [hbot, ← coe_disturbanceEntropyReal_sub_cancellationMutualInfoReal hd hd2 hH_bot hI_top]
      at hle
    exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)
  · exact hpos

/-- **Exponential Shannon Entropy-Power Lower Bound (Equation 5).** -/
theorem shannon_exp_error_power_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ} (hd : Measurable (d n)) (hy : Measurable (y n))
    (hf : Measurable f) (hd2 : MemLp (d n) 2 μ) (he2 : MemLp (residualError d y f n) 2 μ)
    (hH_bot : disturbanceEntropy d μ n ≠ ⊥) (hI_top : cancellationMutualInfo y d μ n ≠ ⊤) :
    (1 / (2 * Real.pi * Real.exp 1)) *
        Real.exp (2 * (disturbanceEntropyReal d μ n - cancellationMutualInfoReal y d μ n)) ≤
      ∫ ω, (residualError d y f n ω) ^ 2 ∂μ := by
  have hD := residualError_integral_sq_pos_of_entropy_ne_bot hd hy hf hd2 he2 hH_bot hI_top
  have hsh := shannon_rate_distortion_lower_bound hd hy hf hd2 he2 hH_bot hI_top hD
  have hexp := Real.exp_le_exp.mpr (by linarith :
    2 * (disturbanceEntropyReal d μ n - cancellationMutualInfoReal y d μ n) ≤
      Real.log (2 * Real.pi * Real.exp 1 * ∫ ω, (residualError d y f n ω) ^ 2 ∂μ))
  rw [Real.exp_log (mul_pos (by positivity) hD)] at hexp
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀' (by positivity)).mpr hexp

/-- **Exponential Shannon Entropy-Power Lower Bound on `processPower` (Equation 5 at $n = 0$).** -/
theorem shannon_exp_processPower_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hd : Measurable (d 0)) (hy : Measurable (y 0))
    (hf : Measurable f) (hd2 : MemLp (d 0) 2 μ) (he2 : MemLp (residualError d y f 0) 2 μ)
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥) (hI_top : cancellationMutualInfo y d μ 0 ≠ ⊤) :
    (1 / (2 * Real.pi * Real.exp 1)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - cancellationMutualInfoReal y d μ 0)) ≤
      processPower (residualError d y f) μ :=
  shannon_exp_error_power_lower_bound hd hy hf hd2 he2 hH_bot hI_top

/-- **First-Order Linearized Shannon Entropy-Power Lower Bound**:
$\frac{1}{2\pi e} e^{2 H(d(n))} (1 - 2 I(y(n); d(n))) \le \mathbb{E}[e(n)^2]$. -/
theorem shannon_linear_two_mul_error_power_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ} (hd : Measurable (d n)) (hy : Measurable (y n))
    (hf : Measurable f) (hd2 : MemLp (d n) 2 μ) (he2 : MemLp (residualError d y f n) 2 μ)
    (hH_bot : disturbanceEntropy d μ n ≠ ⊥) (hI_top : cancellationMutualInfo y d μ n ≠ ⊤) :
    (1 / (2 * Real.pi * Real.exp 1)) * Real.exp (2 * disturbanceEntropyReal d μ n) *
        (1 - 2 * cancellationMutualInfoReal y d μ n) ≤
      ∫ ω, (residualError d y f n ω) ^ 2 ∂μ := by
  refine le_trans ?_ (shannon_exp_error_power_lower_bound hd hy hf hd2 he2 hH_bot hI_top)
  rw [show Real.exp (2 * (disturbanceEntropyReal d μ n - cancellationMutualInfoReal y d μ n)) =
      Real.exp (2 * disturbanceEntropyReal d μ n) *
        Real.exp (-(2 * cancellationMutualInfoReal y d μ n)) from by
      rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [Real.add_one_le_exp (-(2 * cancellationMutualInfoReal y d μ n))]
end ShannonLowerBound
end Papers.arxiv_2505_17877
