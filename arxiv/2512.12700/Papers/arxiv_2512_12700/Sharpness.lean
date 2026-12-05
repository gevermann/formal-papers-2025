module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Yang, "Sharp Time Estimates for
   Some Nonlocal Evolution Equations", arXiv:2512.12700, https://arxiv.org/abs/2512.12700.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12700.Preliminaries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sharpness Argument via Cosine Series and Leibniz Alternating Estimate

This module formalizes the second part of the proof of the sharp time bound for the nonlocal
evolution equation `u_t = d (J * u) - u` under the spectral hypothesis `(H2)` on `û₀`, using
the centered normal kernel `centeredNormal σ`, block cosine integrals `A_k`, `B_k`, `C_n`, and
alternating-series bounds.

## Main declarations

* `Papers.arxiv_2512_12700.IsSpectrumH2`: spectral assumption `(H2)` on `u0hat : ℝ → ℝ`.
* `Papers.arxiv_2512_12700.IsSpectrumH2.pos_of_pos`: strict positivity on `(0, ∞)`.
* `Papers.arxiv_2512_12700.IsSpectrumH2At`: pointwise version of `(H2)` at `x > 0`.
* `Papers.arxiv_2512_12700.nonlocalEvolutionSol_centeredNormal_eq_cos_integral`:
  real cosine representation of `u(t, x)` for `centeredNormal σ` and even `u0hat`.
* `Papers.arxiv_2512_12700.blockA_alternating_sign_pos`,
  `Papers.arxiv_2512_12700.blockB_alternating_sign_pos`,
  `Papers.arxiv_2512_12700.abs_blockA_eq`, `Papers.arxiv_2512_12700.abs_blockB_eq`:
  alternating signs and magnitude identities for `A_k` and `B_k`.
* `Papers.arxiv_2512_12700.blockB_two_sided`, `Papers.arxiv_2512_12700.blockB_zero_two_sided`:
  exponential kernel bounds on `|B_k|`.
* `Papers.arxiv_2512_12700.abs_blockA_strictAnti`,
  `Papers.arxiv_2512_12700.abs_blockB_strictAnti`: strict monotonicity of `|A_k|` and `|B_k|`.
* `Papers.arxiv_2512_12700.leibniz_two_sided_estimate`: two-sided Leibniz estimate for `x > 0`.
* `Papers.arxiv_2512_12700.near_origin_lower_bound`: uniform lower bound on `[0, x₀]`.
* `Papers.arxiv_2512_12700.sharpness_from_H2`: full sharpness statement assuming `IsSpectrumH2`.

## Source correspondence

* `sharptime.tex`:
  - Condition `(H2)`: `IsSpectrumH2`.
  - Step 2 block definitions and properties (i)-(v), Eqs. `(5)-(7)`:
    `blockA`, `blockB`, `blockC`, `blockA_neg`, `blockB_neg`, `blockA_alternating_sign_pos`,
    `blockB_alternating_sign_pos`, `abs_blockA_eq`, `abs_blockB_eq`, `blockB_two_sided`,
    `blockB_zero_two_sided`, `abs_blockA_strictAnti`, `abs_blockB_strictAnti`, `hasSum_blockB`,
    `summable_norm_blockB`, `hasSum_blockC`, `leibniz_two_sided_estimate`.
  - Near-origin estimate and unified sharpness conclusion:
    `near_origin_lower_bound`, `sharpness_from_H2`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Real
open scoped FourierTransform Topology

namespace Papers.arxiv_2512_12700

/-! ### Condition `(H2)` and Local Variants -/

/-- Global spectral condition: `u0hat : ℝ → ℝ` is nonnegative, even, strictly radially
decreasing on `(0, ∞)`, integrable on `ℝ`, and satisfies
`0 < ∫ ξ in 0..(3 / (4 * x)), u0hat ξ * cos (2 * π * x * ξ)` for every `x > 0`. -/
def IsSpectrumH2 (u0hat : ℝ → ℝ) : Prop :=
  (∀ ξ, 0 ≤ u0hat ξ) ∧
  (∀ ξ, u0hat (-ξ) = u0hat ξ) ∧
  StrictAntiOn u0hat (Ioi 0) ∧
  Integrable u0hat ∧
  ∀ x > 0, 0 < ∫ ξ in (0 : ℝ)..(3 / (4 * x)), u0hat ξ * Real.cos (2 * Real.pi * x * ξ)

/-- Unfolding lemma for `IsSpectrumH2`. -/
theorem isSpectrumH2_iff (u0hat : ℝ → ℝ) :
    IsSpectrumH2 u0hat ↔
      (∀ ξ, 0 ≤ u0hat ξ) ∧ (∀ ξ, u0hat (-ξ) = u0hat ξ) ∧ StrictAntiOn u0hat (Ioi 0) ∧
        Integrable u0hat ∧
        ∀ x > 0, 0 < ∫ ξ in (0 : ℝ)..(3 / (4 * x)), u0hat ξ * Real.cos (2 * Real.pi * x * ξ) :=
  Iff.rfl

/-- Pointwise spectral condition at a single `x > 0`. -/
def IsSpectrumH2At (u0hat : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ ξ, 0 ≤ u0hat ξ) ∧
  (∀ ξ, u0hat (-ξ) = u0hat ξ) ∧
  StrictAntiOn u0hat (Ioi 0) ∧
  Integrable u0hat ∧
  0 < ∫ ξ in (0 : ℝ)..(3 / (4 * x)), u0hat ξ * Real.cos (2 * Real.pi * x * ξ)

/-- Unfolding lemma for `IsSpectrumH2At`. -/
theorem isSpectrumH2At_iff (u0hat : ℝ → ℝ) (x : ℝ) :
    IsSpectrumH2At u0hat x ↔
      (∀ ξ, 0 ≤ u0hat ξ) ∧ (∀ ξ, u0hat (-ξ) = u0hat ξ) ∧ StrictAntiOn u0hat (Ioi 0) ∧
        Integrable u0hat ∧
        0 < ∫ ξ in (0 : ℝ)..(3 / (4 * x)), u0hat ξ * Real.cos (2 * Real.pi * x * ξ) :=
  Iff.rfl

/-- `IsSpectrumH2` implies `IsSpectrumH2At` at every `x > 0`. -/
theorem IsSpectrumH2.at {u0hat : ℝ → ℝ} (hu : IsSpectrumH2 u0hat) {x : ℝ} (hx : 0 < x) :
    IsSpectrumH2At u0hat x :=
  ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2 x hx⟩

/-- Under `IsSpectrumH2At`, `u0hat ξ` is strictly positive on `(0, ∞)`. -/
theorem IsSpectrumH2At.pos_of_pos {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀)
    {ξ : ℝ} (hξ : 0 < ξ) : 0 < u0hat ξ :=
  lt_of_le_of_lt (hu.1 (ξ + 1)) (hu.2.2.1 hξ (mem_Ioi.mpr (by linarith)) (by linarith))

/-- Under `IsSpectrumH2`, `u0hat ξ` is strictly positive on `(0, ∞)`. -/
theorem IsSpectrumH2.pos_of_pos {u0hat : ℝ → ℝ} (hu : IsSpectrumH2 u0hat) {ξ : ℝ} (hξ : 0 < ξ) :
    0 < u0hat ξ :=
  lt_of_le_of_lt (hu.1 (ξ + 1)) (hu.2.2.1 hξ (mem_Ioi.mpr (by linarith)) (by linarith))

/-- Under `IsSpectrumH2At`, `u0hat ξ < u0hat η` whenever `0 < |η| < |ξ|` (in fact `η = 0` is
handled separately when needed, while `η ≠ 0` gives strict inequality). -/
theorem IsSpectrumH2At.strictAnti_abs {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀)
    {η ξ : ℝ} (hη : η ≠ 0) (hlt : |η| < |ξ|) : u0hat ξ < u0hat η := by
  have h1 : 0 < |η| := abs_pos.mpr hη
  have h2 : 0 < |ξ| := h1.trans hlt
  have hev : ∀ z : ℝ, u0hat z = u0hat |z| := fun z ↦ by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz, hu.2.1]
  rw [hev ξ, hev η]
  exact hu.2.2.1 h1 h2 hlt

/-- Integrability of `fun ξ ↦ exp (t * (d * exp (-2π²σ²ξ²) - 1)) * u0hat ξ`. -/
theorem integrable_damped_centeredNormal_mul {d σ t : ℝ} (hσ : 0 < σ) {u0hat : ℝ → ℝ}
    (hu0 : Integrable u0hat) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) * u0hat ξ) := by
  have hJ := isKernelH1_centeredNormal hσ
  have hsym := integrable_nonlocalEvolutionSymbol_mul (d := d) hJ hu0.ofReal t
  have hre : Integrable (fun ξ : ℝ ↦
      Complex.reCLM (nonlocalEvolutionSymbol d (centeredNormal σ) t ξ * (u0hat ξ : ℂ))) :=
    Complex.reCLM.integrable_comp hsym
  refine hre.congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, nonlocalEvolutionSymbol_def, kernelFourier_centeredNormal hσ ξ]
  have heq : (t : ℂ) * ((d : ℂ) * (Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) : ℂ) - 1) =
      ((t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, ← ofReal_exp, ← ofReal_mul, ofReal_re]

/-! ### Cosine Representation and Symmetry -/

/-- The real integrand `exp (t * (d * exp (-2π²σ²ξ²) - 1)) * u0hat ξ`. -/
def realEvolvedSpectrum (d σ : ℝ) (u0hat : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) * u0hat ξ

/-- Defining formula for `realEvolvedSpectrum`. -/
theorem realEvolvedSpectrum_def (d σ : ℝ) (u0hat : ℝ → ℝ) (t ξ : ℝ) :
    realEvolvedSpectrum d σ u0hat t ξ =
      Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) * u0hat ξ :=
  rfl

/-- `realEvolvedSpectrum` is even in `ξ` when `u0hat` is even. -/
theorem realEvolvedSpectrum_neg (d σ : ℝ) {u0hat : ℝ → ℝ} (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ)
    (t ξ : ℝ) :
    realEvolvedSpectrum d σ u0hat t (-ξ) = realEvolvedSpectrum d σ u0hat t ξ := by
  simp [realEvolvedSpectrum_def, heven ξ]

/-- `realEvolvedSpectrum` is nonnegative when `u0hat` is nonnegative. -/
theorem realEvolvedSpectrum_nonneg (d σ : ℝ) {u0hat : ℝ → ℝ} (hnn : ∀ ξ, 0 ≤ u0hat ξ)
    (t ξ : ℝ) :
    0 ≤ realEvolvedSpectrum d σ u0hat t ξ :=
  mul_nonneg (Real.exp_pos _).le (hnn ξ)

/-- `realEvolvedSpectrum` is strictly radially decreasing on `(0, ∞)` for `d > 0`, `t > 0`,
`σ > 0`, and strictly decreasing `u0hat` on `(0, ∞)`. -/
theorem realEvolvedSpectrum_strictAntiOn {d σ t : ℝ} (hd : 0 < d) (hσ : 0 < σ) (ht : 0 < t)
    {u0hat : ℝ → ℝ} (hnn : ∀ ξ, 0 ≤ u0hat ξ) (hanti : StrictAntiOn u0hat (Ioi 0)) :
    StrictAntiOn (realEvolvedSpectrum d σ u0hat t) (Ioi 0) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  dsimp only [realEvolvedSpectrum_def]
  have hsq : ξ₁ ^ 2 < ξ₂ ^ 2 := by nlinarith [mem_Ioi.mp hξ₁, mem_Ioi.mp hξ₂]
  have hpi : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
  have hexp_j : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ₂ ^ 2) <
      Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ₁ ^ 2) := by
    rw [Real.exp_lt_exp]; nlinarith
  have hexp_t : Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ₂ ^ 2) - 1)) <
      Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ₁ ^ 2) - 1)) := by
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_left (by nlinarith) ht
  exact mul_lt_mul' hexp_t.le (hanti hξ₁ hξ₂ hlt) (hnn ξ₂) (Real.exp_pos _)

/-- Integrability of `realEvolvedSpectrum d σ u0hat t`. -/
theorem integrable_realEvolvedSpectrum (d : ℝ) {σ : ℝ} (hσ : 0 < σ) {u0hat : ℝ → ℝ}
    (hu0 : Integrable u0hat) (t : ℝ) :
    Integrable (realEvolvedSpectrum d σ u0hat t) :=
  integrable_damped_centeredNormal_mul hσ hu0

private lemma integrable_u0hat_mul_cos {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun ξ ↦ f ξ * Real.cos (2 * Real.pi * x * ξ)) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop))
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma integrable_u0hat_mul_sin {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun ξ ↦ f ξ * Real.sin (2 * Real.pi * x * ξ)) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop))
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma integrable_evolved_mul_cos (d : ℝ) {σ : ℝ} (hσ : 0 < σ) {u0hat : ℝ → ℝ}
    (hu0 : Integrable u0hat) (t x : ℝ) :
    Integrable (fun ξ ↦ realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ)) :=
  integrable_u0hat_mul_cos (integrable_realEvolvedSpectrum d hσ hu0 t) x

private lemma evolvedWeight_strictAntiOn {d σ t : ℝ} (hd : 0 < d) (hσ : 0 < σ) (ht : 0 < t) :
    StrictAntiOn (fun ξ : ℝ ↦
      Real.exp (t * (d * (kernelFourier (centeredNormal σ) ξ).re - 1))) (Ici 0) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  simp only [kernelFourier_centeredNormal hσ, ofReal_re, Real.exp_lt_exp]
  have hsq : ξ₁ ^ 2 < ξ₂ ^ 2 := by nlinarith [mem_Ici.mp hξ₁, mem_Ici.mp hξ₂]
  have hpi : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
  have hexp : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ₂ ^ 2) <
      Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ₁ ^ 2) := by
    rw [Real.exp_lt_exp]; nlinarith
  exact mul_lt_mul_of_pos_left (by nlinarith) ht

/-- Cosine integral representation of `nonlocalEvolutionSol d (centeredNormal σ) (u0hat ∘ ℝ→ℂ) t x`
for even real `u0hat ∈ L¹(ℝ)`. Notice both imaginary part vanishes and real part equals the cosine
integral. -/
theorem nonlocalEvolutionSol_centeredNormal_eq_cos_integral (d : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {u0hat : ℝ → ℝ} (hu0 : Integrable u0hat) (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ)
    (t x : ℝ) :
    nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x =
      ((∫ ξ : ℝ, realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) : ℝ) : ℂ) := by
  rw [nonlocalEvolutionSol_def, Real.fourierInv_eq]
  have hre_eq : ∀ ξ : ℝ, 𝐞 (inner ℝ ξ x) •
      (nonlocalEvolutionSymbol d (centeredNormal σ) t ξ * (u0hat ξ : ℂ)) =
      ((realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) : ℝ) : ℂ) +
        Complex.I *
          ((realEvolvedSpectrum d σ u0hat t ξ * Real.sin (2 * Real.pi * x * ξ) : ℝ) : ℂ) := by
    intro ξ
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      nonlocalEvolutionSymbol_def, kernelFourier_centeredNormal hσ ξ]
    have hmul_eq : (t : ℂ) * ((d : ℂ) *
        (Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) : ℂ) - 1) =
        ((t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul_eq, ← Complex.ofReal_exp]
    have htrig : Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * I) =
        (Real.cos (2 * Real.pi * x * ξ) : ℂ) +
          (Real.sin (2 * Real.pi * x * ξ) : ℂ) * Complex.I := by
      rw [RCLike.inner_apply, conj_trivial, Complex.exp_mul_I]
      have harg : (↑(2 * Real.pi * (x * ξ)) : ℂ) = ↑(2 * Real.pi * x * ξ) := by
        congr 1; ring
      rw [harg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [htrig]
    simp only [realEvolvedSpectrum_def, ofReal_mul]
    ring
  have hodd_zero : ∫ ξ : ℝ,
      realEvolvedSpectrum d σ u0hat t ξ * Real.sin (2 * Real.pi * x * ξ) = 0 := by
    have hsymm := integral_neg_eq_self
      (fun ξ : ℝ ↦ realEvolvedSpectrum d σ u0hat t ξ * Real.sin (2 * Real.pi * x * ξ)) volume
    have hneg : (fun ξ : ℝ ↦
        realEvolvedSpectrum d σ u0hat t (-ξ) * Real.sin (2 * Real.pi * x * (-ξ))) =
        fun ξ : ℝ ↦ -(realEvolvedSpectrum d σ u0hat t ξ * Real.sin (2 * Real.pi * x * ξ)) := by
      funext ξ
      rw [realEvolvedSpectrum_neg d σ heven t ξ, mul_neg, Real.sin_neg, mul_neg]
    rw [hneg, integral_neg] at hsymm
    linarith
  have hF_int : Integrable (fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ x) •
      (nonlocalEvolutionSymbol d (centeredNormal σ) t ξ * (u0hat ξ : ℂ))) := by
    have hint := integrable_nonlocalEvolutionSymbol_mul (d := d)
      (isKernelH1_centeredNormal hσ) hu0.ofReal t
    have hc : Continuous fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ x) :=
      Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
    refine hint.norm.mono' (hc.aestronglyMeasurable.smul hint.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    exact (Circle.norm_smul _ _).le
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hF_int, ofReal_re]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [Complex.reCLM_apply, hre_eq ξ]
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]; ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hF_int, ofReal_im]
    have him : ∫ ξ : ℝ, Complex.imCLM (𝐞 (inner ℝ ξ x) •
        (nonlocalEvolutionSymbol d (centeredNormal σ) t ξ * (u0hat ξ : ℂ))) =
        ∫ ξ : ℝ, realEvolvedSpectrum d σ u0hat t ξ * Real.sin (2 * Real.pi * x * ξ) :=
      integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [Complex.imCLM_apply, hre_eq ξ]
        simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, one_mul, mul_zero, zero_add])
    rw [him, hodd_zero]

/-- Evenness of `nonlocalEvolutionSol d (centeredNormal σ) (u0hat ∘ ℝ→ℂ) t` in `x`. -/
theorem nonlocalEvolutionSol_centeredNormal_neg (d : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {u0hat : ℝ → ℝ} (hu0 : Integrable u0hat) (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ)
    (t x : ℝ) :
    nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t (-x) =
      nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x := by
  rw [nonlocalEvolutionSol_centeredNormal_eq_cos_integral d hσ hu0 heven t (-x),
    nonlocalEvolutionSol_centeredNormal_eq_cos_integral d hσ hu0 heven t x]
  congr 2; ext ξ
  rw [show 2 * Real.pi * (-x) * ξ = -(2 * Real.pi * x * ξ) by ring, Real.cos_neg]

/-! ### Block Integrals `A_k`, `B_k`, `C_n` and Alternating-Series Properties -/

/-- Block integral `A_k(x) = ∫_{(2k - 1)/(4x)}^{(2k + 1)/(4x)} u0hat(ξ) cos(2π x ξ) dξ`. -/
def blockA (u0hat : ℝ → ℝ) (x : ℝ) (k : ℤ) : ℝ :=
  ∫ ξ in (((2 * (k : ℝ) - 1) / (4 * x)))..(((2 * (k : ℝ) + 1) / (4 * x))),
    u0hat ξ * Real.cos (2 * Real.pi * x * ξ)

/-- Block integral `B_k(t, x) = ∫_{(2k - 1)/(4x)}^{(2k + 1)/(4x)} exp(t(d Ĵ_σ(ξ) - 1)) u0hat(ξ)
cos(2π x ξ) dξ`. -/
def blockB (d σ : ℝ) (u0hat : ℝ → ℝ) (t x : ℝ) (k : ℤ) : ℝ :=
  ∫ ξ in (((2 * (k : ℝ) - 1) / (4 * x)))..(((2 * (k : ℝ) + 1) / (4 * x))),
    realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ)

/-- Folded block sum `C_0 = B_0`, `C_n = B_n + B_{-n}` for `n > 0`. -/
def blockC (d σ : ℝ) (u0hat : ℝ → ℝ) (t x : ℝ) : ℕ → ℝ
  | 0 => blockB d σ u0hat t x 0
  | n + 1 => blockB d σ u0hat t x (n + 1 : ℕ) + blockB d σ u0hat t x (-(n + 1 : ℕ))

/-- Defining formula for `blockA`. -/
theorem blockA_def (u0hat : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    blockA u0hat x k =
      ∫ ξ in (((2 * (k : ℝ) - 1) / (4 * x)))..(((2 * (k : ℝ) + 1) / (4 * x))),
        u0hat ξ * Real.cos (2 * Real.pi * x * ξ) :=
  rfl

/-- Defining formula for `blockB`. -/
theorem blockB_def (d σ : ℝ) (u0hat : ℝ → ℝ) (t x : ℝ) (k : ℤ) :
    blockB d σ u0hat t x k =
      ∫ ξ in (((2 * (k : ℝ) - 1) / (4 * x)))..(((2 * (k : ℝ) + 1) / (4 * x))),
        realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) :=
  rfl

/-- Unfolding formula for `blockC` at `0`. -/
theorem blockC_zero (d σ : ℝ) (u0hat : ℝ → ℝ) (t x : ℝ) :
    blockC d σ u0hat t x 0 = blockB d σ u0hat t x 0 :=
  rfl

/-- Unfolding formula for `blockC` at `n + 1`. -/
theorem blockC_succ (d σ : ℝ) (u0hat : ℝ → ℝ) (t x : ℝ) (n : ℕ) :
    blockC d σ u0hat t x (n + 1) =
      blockB d σ u0hat t x (n + 1 : ℕ) + blockB d σ u0hat t x (-(n + 1 : ℕ)) :=
  rfl

private lemma integral_block_neg {f : ℝ → ℝ} (heven : ∀ ξ, f (-ξ) = f ξ) (x : ℝ) (k : ℤ) :
    ∫ ξ in (((2 * ((-k : ℤ) : ℝ) - 1) / (4 * x)))..(((2 * ((-k : ℤ) : ℝ) + 1) / (4 * x))),
      f ξ * Real.cos (2 * Real.pi * x * ξ) =
    ∫ ξ in (((2 * (k : ℝ) - 1) / (4 * x)))..(((2 * (k : ℝ) + 1) / (4 * x))),
      f ξ * Real.cos (2 * Real.pi * x * ξ) := by
  have hcomp := intervalIntegral.integral_comp_neg
    (a := ((2 * (-k : ℝ) - 1) / (4 * x))) (b := ((2 * (-k : ℝ) + 1) / (4 * x)))
    (fun ξ ↦ f ξ * Real.cos (2 * Real.pi * x * ξ))
  have heq_f : (fun ξ : ℝ ↦ f (-ξ) * Real.cos (2 * Real.pi * x * (-ξ))) =
      fun ξ ↦ f ξ * Real.cos (2 * Real.pi * x * ξ) := by
    funext ξ; rw [heven ξ, mul_neg, Real.cos_neg]
  simp_rw [heq_f] at hcomp
  rw [show -((2 * (-k : ℝ) + 1) / (4 * x)) = (2 * (k : ℝ) - 1) / (4 * x) by ring,
    show -((2 * (-k : ℝ) - 1) / (4 * x)) = (2 * (k : ℝ) + 1) / (4 * x) by ring] at hcomp
  simpa using hcomp

/-- Evenness symmetry `A_{-k} = A_k` when `u0hat` is even. -/
theorem blockA_neg {u0hat : ℝ → ℝ} (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ) (x : ℝ) (k : ℤ) :
    blockA u0hat x (-k) = blockA u0hat x k :=
  integral_block_neg heven x k

/-- Evenness symmetry `B_{-k} = B_k` when `u0hat` is even. -/
theorem blockB_neg (d : ℝ) (σ : ℝ) {u0hat : ℝ → ℝ} (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ)
    (t x : ℝ) (k : ℤ) :
    blockB d σ u0hat t x (-k) = blockB d σ u0hat t x k :=
  integral_block_neg (realEvolvedSpectrum_neg d σ heven t) x k

/-- Sign-shifted integral identity on `[(2k-1)/(4x), (2k+1)/(4x)]`: shifting `ξ = η + k/(2x)`
gives `(-1)^k * ∫_{-1/(4x)}^{1/(4x)} f(η + k/(2x)) cos(2π x η) dη`. -/
private lemma integral_block_shift {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (k : ℤ) :
    (∫ ξ in (((2 * (k : ℝ) - 1) / (4 * x)))..(((2 * (k : ℝ) + 1) / (4 * x))),
      f ξ * Real.cos (2 * Real.pi * x * ξ)) =
      ((-1 : ℝ) ^ k) * ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
        f (η + (k : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η) := by
  have hshift := intervalIntegral.integral_comp_add_right
    (fun ξ ↦ f ξ * Real.cos (2 * Real.pi * x * ξ)) ((k : ℝ) / (2 * x))
    (a := -(1 / (4 * x))) (b := 1 / (4 * x))
  have ha : -(1 / (4 * x)) + (k : ℝ) / (2 * x) = (2 * (k : ℝ) - 1) / (4 * x) := by
    field_simp [hx.ne']; ring
  have hb : 1 / (4 * x) + (k : ℝ) / (2 * x) = (2 * (k : ℝ) + 1) / (4 * x) := by
    field_simp [hx.ne']; ring
  rw [ha, hb] at hshift
  rw [← hshift, ← intervalIntegral.integral_const_mul]
  congr 1; funext η
  have harg : 2 * Real.pi * x * (η + (k : ℝ) / (2 * x)) =
      2 * Real.pi * x * η + (k : ℝ) * Real.pi := by
    field_simp [hx.ne']
  rw [harg, Real.cos_add_int_mul_pi]
  ring

/-- Helper: `cos (2 * π * x * η) > 0` for `η ∈ (-1 / (4 * x), 1 / (4 * x))` when `x > 0`. -/
private lemma cos_two_pi_mul_pos {x η : ℝ} (hx : 0 < x)
    (hη : η ∈ Ioo (-(1 / (4 * x))) (1 / (4 * x))) :
    0 < Real.cos (2 * Real.pi * x * η) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · calc -(Real.pi / 2) = (2 * Real.pi * x) * (-(1 / (4 * x))) := by
          field_simp [hx.ne']; norm_num
      _ < (2 * Real.pi * x) * η := mul_lt_mul_of_pos_left hη.1 (by positivity)
  · calc (2 * Real.pi * x) * η < (2 * Real.pi * x) * (1 / (4 * x)) :=
          mul_lt_mul_of_pos_left hη.2 (by positivity)
      _ = Real.pi / 2 := by field_simp [hx.ne']; norm_num

/-- Helper: if `f` is `AE` nonnegative on `(-1/(4x), 1/(4x))` and strictly positive on
`(0, 1/(4x))`, then `∫ η in (-1/(4x))..(1/(4x)), f η * cos (2π x η) > 0`. -/
private lemma integral_symm_cos_pos_ae {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_int : IntervalIntegrable (fun η ↦ f η * Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)))
    (hf_ae : ∀ η ∈ Ioo (-(1 / (4 * x))) (1 / (4 * x)), η ≠ 0 → 0 ≤ f η)
    (hf_pos : ∀ η ∈ Ioo 0 (1 / (4 * x)), 0 < f η) :
    0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)), f η * Real.cos (2 * Real.pi * x * η) := by
  have hle : -(1 / (4 * x)) < 1 / (4 * x) := by
    have : (0 : ℝ) < 1 / (4 * x) := by positivity
    linarith
  rw [intervalIntegral.integral_of_le hle.le, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
  · have hne : ∀ᵐ η : ℝ ∂volume, η ≠ 0 := ae_iff.mpr (by simp)
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [hne] with η hη0
    intro hη
    exact mul_nonneg (hf_ae η hη hη0) (cos_two_pi_mul_pos hx hη).le
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle.le).mp hf_int
  · have hsub : Ioo 0 (1 / (4 * x)) ⊆ Function.support (fun η ↦
        f η * Real.cos (2 * Real.pi * x * η)) ∩ Ioo (-(1 / (4 * x))) (1 / (4 * x)) := by
      intro η hη
      have hη_big : η ∈ Ioo (-(1 / (4 * x))) (1 / (4 * x)) :=
        ⟨lt_trans (neg_lt_zero.mpr (by positivity)) hη.1, hη.2⟩
      refine ⟨?_, hη_big⟩
      rw [Function.mem_support]
      exact (mul_pos (hf_pos η hη) (cos_two_pi_mul_pos hx hη_big)).ne'
    have hpos_m : 0 < volume (Ioo 0 (1 / (4 * x))) := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
      positivity
    exact lt_of_lt_of_le hpos_m (measure_mono hsub)

/-- Strict positivity of an integral over `(-1/(4x), 1/(4x))` against `cos(2π x η)` when `f` is
nonnegative and strictly positive on `(0, 1/(4x))`. -/
private lemma integral_symm_cos_pos {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_int : IntervalIntegrable (fun η ↦ f η * Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)))
    (hf_nn : ∀ η ∈ Ioo (-(1 / (4 * x))) (1 / (4 * x)), 0 ≤ f η)
    (hf_pos : ∀ η ∈ Ioo 0 (1 / (4 * x)), 0 < f η) :
    0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)), f η * Real.cos (2 * Real.pi * x * η) :=
  integral_symm_cos_pos_ae hx hf_int (fun η hη _ ↦ hf_nn η hη) hf_pos

private lemma block_shift_alternating_sign_pos {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_pos : ∀ {ξ : ℝ}, ξ ≠ 0 → 0 < f ξ) {x : ℝ} (hx : 0 < x)
    (k : ℤ) :
    0 < ((-1 : ℝ) ^ k) *
      ∫ ξ in (((2 * (k : ℝ) - 1) / (4 * x)))..(((2 * (k : ℝ) + 1) / (4 * x))),
        f ξ * Real.cos (2 * Real.pi * x * ξ) := by
  rw [integral_block_shift hx k]
  have hsq : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k *
      ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
        f (η + (k : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η)) =
      ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
        f (η + (k : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η) := by
    rw [← mul_assoc, ← mul_zpow]
    norm_num
  rw [hsq]
  have hint_sh : IntervalIntegrable (fun η ↦
      f (η + (k : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)) :=
    (integrable_u0hat_mul_cos (hf_int.comp_add_right ((k : ℝ) / (2 * x))) x).intervalIntegrable
  refine integral_symm_cos_pos hx hint_sh (fun η _ ↦ hf_nn _) (fun η hη ↦ ?_)
  refine hf_pos ?_
  rcases le_or_gt 0 k with hk | hk
  · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_div : 0 ≤ (k : ℝ) / (2 * x) := by positivity
    linarith [hη.1]
  · have hk_le : k ≤ -1 := by lia
    have hk_r : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
    have hlt : η + (k : ℝ) / (2 * x) < 0 := by
      have h1 : η < 1 / (4 * x) := hη.2
      have h2 : (k : ℝ) / (2 * x) ≤ -(1 / (2 * x)) := by
        rw [show -(1 / (2 * x)) = (-1 : ℝ) / (2 * x) by ring]
        exact div_le_div_of_nonneg_right hk_r (by positivity)
      have h3 : 1 / (4 * x) + (-(1 / (2 * x))) = -(1 / (4 * x)) := by
        field_simp [hx.ne']; ring
      linarith [show (0 : ℝ) < 1 / (4 * x) by positivity]
    exact hlt.ne

/-- Alternating signs `0 < (-1)^k * blockA u0hat x k` for all `k : ℤ` and `x > 0`
under `IsSpectrumH2At u0hat x₀`. -/
theorem blockA_alternating_sign_pos {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀)
    {x : ℝ} (hx : 0 < x) (k : ℤ) :
    0 < ((-1 : ℝ) ^ k) * blockA u0hat x k := by
  rw [blockA_def]
  refine block_shift_alternating_sign_pos hu.2.2.2.1 hu.1 (fun {ξ} hξ ↦ ?_) hx k
  rcases lt_or_gt_of_ne hξ with h | h
  · rw [← neg_neg ξ, hu.2.1]
    exact hu.pos_of_pos (neg_pos.mpr h)
  · exact hu.pos_of_pos h

/-- Alternating signs `0 < (-1)^k * blockB d σ u0hat t x k` for all `k : ℤ` and `x > 0`
when `σ > 0` under `IsSpectrumH2At u0hat x₀`. -/
theorem blockB_alternating_sign_pos (d : ℝ) {σ : ℝ} (hσ : 0 < σ) {u0hat : ℝ → ℝ} {x₀ : ℝ}
    (hu : IsSpectrumH2At u0hat x₀) (t : ℝ) {x : ℝ} (hx : 0 < x) (k : ℤ) :
    0 < ((-1 : ℝ) ^ k) * blockB d σ u0hat t x k := by
  rw [blockB_def]
  refine block_shift_alternating_sign_pos (integrable_realEvolvedSpectrum d hσ hu.2.2.2.1 t)
    (realEvolvedSpectrum_nonneg d σ hu.1 t) (fun {ξ} hξ ↦ ?_) hx k
  rw [realEvolvedSpectrum_def]
  refine mul_pos (Real.exp_pos _) ?_
  rcases lt_or_gt_of_ne hξ with h | h
  · rw [← neg_neg ξ, hu.2.1]
    exact hu.pos_of_pos (neg_pos.mpr h)
  · exact hu.pos_of_pos h

/-- Magnitude identity `|A_k| = (-1)^k * A_k` for all `k : ℤ` and `x > 0`. -/
theorem abs_blockA_eq {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀)
    {x : ℝ} (hx : 0 < x) (k : ℤ) :
    |blockA u0hat x k| = ((-1 : ℝ) ^ k) * blockA u0hat x k := by
  have hpos := blockA_alternating_sign_pos hu hx k
  have habs : |(-1 : ℝ) ^ k * blockA u0hat x k| = |blockA u0hat x k| := by
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [← habs, abs_of_pos hpos]

/-- Magnitude identity `|B_k| = (-1)^k * B_k` for all `k : ℤ` and `x > 0`. -/
theorem abs_blockB_eq (d : ℝ) {σ : ℝ} (hσ : 0 < σ) {u0hat : ℝ → ℝ} {x₀ : ℝ}
    (hu : IsSpectrumH2At u0hat x₀) (t : ℝ) {x : ℝ} (hx : 0 < x) (k : ℤ) :
    |blockB d σ u0hat t x k| = ((-1 : ℝ) ^ k) * blockB d σ u0hat t x k := by
  have hpos := blockB_alternating_sign_pos d hσ hu t hx k
  have habs : |(-1 : ℝ) ^ k * blockB d σ u0hat t x k| = |blockB d σ u0hat t x k| := by
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [← habs, abs_of_pos hpos]

/-- Two-sided bound on `|B_k|` for `|k| ≥ 1` (`0 < d, σ, t, x`, `IsSpectrumH2At`):
`|A_k| * exp (t * (d * Ĵ_σ((2|k|+1)/(4x)) - 1)) < |B_k| <
  |A_k| * exp (t * (d * Ĵ_σ((2|k|-1)/(4x)) - 1))`. -/
theorem blockB_two_sided {d σ t x : ℝ} (hd : 0 < d) (hσ : 0 < σ) (ht : 0 < t)
    (hx : 0 < x) {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀)
    {k : ℤ} (hk : 1 ≤ |k|) :
    |blockA u0hat x k| *
        Real.exp (t * (d * (kernelFourier (centeredNormal σ)
          ((2 * (|k| : ℝ) + 1) / (4 * x))).re - 1)) <
      |blockB d σ u0hat t x k| ∧
    |blockB d σ u0hat t x k| <
      |blockA u0hat x k| *
        Real.exp (t * (d * (kernelFourier (centeredNormal σ)
          ((2 * (|k| : ℝ) - 1) / (4 * x))).re - 1)) := by
  set m : ℤ := |k| with hm_def
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
  have hAk_eq : blockA u0hat x k = blockA u0hat x m := by
    rcases le_or_gt 0 k with h | h
    · rw [hm_def, abs_of_nonneg h]
    · rw [hm_def, abs_of_neg h, blockA_neg hu.2.1]
  have hBk_eq : blockB d σ u0hat t x k = blockB d σ u0hat t x m := by
    rcases le_or_gt 0 k with h | h
    · rw [hm_def, abs_of_nonneg h]
    · rw [hm_def, abs_of_neg h, blockB_neg d σ hu.2.1]
  rw [hAk_eq, hBk_eq]
  let w : ℝ → ℝ := fun ξ ↦
    Real.exp (t * (d * (kernelFourier (centeredNormal σ) ξ).re - 1))
  have hrew : ∀ ξ : ℝ, realEvolvedSpectrum d σ u0hat t ξ = w ξ * u0hat ξ := fun ξ ↦ by
    simp only [w, realEvolvedSpectrum_def, kernelFourier_centeredNormal hσ ξ, ofReal_re]
  have hAm_abs : |blockA u0hat x m| =
      ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
        u0hat (η + (m : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η) := by
    rw [abs_blockA_eq hu hx m, blockA_def, integral_block_shift hx m, ← mul_assoc, ← mul_zpow]
    norm_num
  have hBm_abs : |blockB d σ u0hat t x m| =
      ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
        w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x)) *
          Real.cos (2 * Real.pi * x * η) := by
    rw [abs_blockB_eq d hσ hu t hx m, blockB_def, integral_block_shift hx m,
      ← mul_assoc, ← mul_zpow]
    simp_rw [hrew]
    norm_num
  have hintA_sh : IntervalIntegrable (fun η ↦
      u0hat (η + (m : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)) :=
    (integrable_u0hat_mul_cos (hu.2.2.2.1.comp_add_right ((m : ℝ) / (2 * x))) x).intervalIntegrable
  have hintB_sh : IntervalIntegrable (fun η ↦
      w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x)) *
        Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)) := by
    have h1 := (integrable_realEvolvedSpectrum d hσ hu.2.2.2.1 t).comp_add_right
      ((m : ℝ) / (2 * x))
    simpa only [← hrew] using (integrable_u0hat_mul_cos h1 x).intervalIntegrable
  set a : ℝ := (2 * (m : ℝ) - 1) / (4 * x)
  set b : ℝ := (2 * (m : ℝ) + 1) / (4 * x)
  have ha_eq : -(1 / (4 * x)) + (m : ℝ) / (2 * x) = a := by
    dsimp only [a]; field_simp [hx.ne']; ring
  have hb_eq : 1 / (4 * x) + (m : ℝ) / (2 * x) = b := by
    dsimp only [b]; field_simp [hx.ne']; ring
  have ha_pos : 0 < a := by
    dsimp only [a]
    exact div_pos (by linarith) (by positivity)
  have hw_anti := evolvedWeight_strictAntiOn hd hσ ht
  have h_mem (η : ℝ) (hη : η ∈ Ioo (-(1 / (4 * x))) (1 / (4 * x))) :
      a < η + (m : ℝ) / (2 * x) ∧ η + (m : ℝ) / (2 * x) < b := by
    constructor <;> linarith [hη.1, hη.2, ha_eq, hb_eq]
  have hA_int_sh : Integrable (fun η ↦ u0hat (η + (m : ℝ) / (2 * x))) :=
    hu.2.2.2.1.comp_add_right ((m : ℝ) / (2 * x))
  have hB_int_sh : Integrable (fun η ↦ w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x))) :=
    ((integrable_realEvolvedSpectrum d hσ hu.2.2.2.1 t).comp_add_right
      ((m : ℝ) / (2 * x))).congr (Eventually.of_forall fun η ↦ hrew _)
  have h_lo : 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
      (w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x)) -
        w b * u0hat (η + (m : ℝ) / (2 * x))) * Real.cos (2 * Real.pi * x * η) := by
    refine integral_symm_cos_pos hx
      (integrable_u0hat_mul_cos (hB_int_sh.sub (hA_int_sh.const_mul (w b))) x).intervalIntegrable
      (fun η hη ↦ ?_) (fun η hη ↦ ?_)
    · have ⟨h1, h2⟩ := h_mem η hη
      have hξ_pos : 0 < η + (m : ℝ) / (2 * x) := ha_pos.trans h1
      have hw_lt := hw_anti (mem_Ici.mpr hξ_pos.le) (mem_Ici.mpr (hξ_pos.trans h2).le) h2
      rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr hw_lt.le) (hu.pos_of_pos hξ_pos).le
    · have ⟨h1, h2⟩ := h_mem η ⟨lt_trans (neg_lt_zero.mpr (by positivity)) hη.1, hη.2⟩
      have hξ_pos : 0 < η + (m : ℝ) / (2 * x) := ha_pos.trans h1
      have hw_lt := hw_anti (mem_Ici.mpr hξ_pos.le) (mem_Ici.mpr (hξ_pos.trans h2).le) h2
      rw [← sub_mul]; exact mul_pos (sub_pos.mpr hw_lt) (hu.pos_of_pos hξ_pos)
  have h_hi : 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
      (w a * u0hat (η + (m : ℝ) / (2 * x)) -
        w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x))) *
        Real.cos (2 * Real.pi * x * η) := by
    refine integral_symm_cos_pos hx
      (integrable_u0hat_mul_cos ((hA_int_sh.const_mul (w a)).sub hB_int_sh) x).intervalIntegrable
      (fun η hη ↦ ?_) (fun η hη ↦ ?_)
    · have ⟨h1, _⟩ := h_mem η hη
      have hξ_pos : 0 < η + (m : ℝ) / (2 * x) := ha_pos.trans h1
      have hw_lt := hw_anti (mem_Ici.mpr ha_pos.le) (mem_Ici.mpr hξ_pos.le) h1
      rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr hw_lt.le) (hu.pos_of_pos hξ_pos).le
    · have ⟨h1, _⟩ := h_mem η ⟨lt_trans (neg_lt_zero.mpr (by positivity)) hη.1, hη.2⟩
      have hξ_pos : 0 < η + (m : ℝ) / (2 * x) := ha_pos.trans h1
      have hw_lt := hw_anti (mem_Ici.mpr ha_pos.le) (mem_Ici.mpr hξ_pos.le) h1
      rw [← sub_mul]; exact mul_pos (sub_pos.mpr hw_lt) (hu.pos_of_pos hξ_pos)
  have hlo' : |blockA u0hat x m| * w b < |blockB d σ u0hat t x m| := by
    refine sub_pos.mp ?_
    calc 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
          (w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x)) -
            w b * u0hat (η + (m : ℝ) / (2 * x))) * Real.cos (2 * Real.pi * x * η) := h_lo
      _ = ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
          w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x)) *
            Real.cos (2 * Real.pi * x * η) -
            w b * (u0hat (η + (m : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η)) := by
          congr 1; funext η; ring
      _ = |blockB d σ u0hat t x m| - |blockA u0hat x m| * w b := by
          rw [intervalIntegral.integral_sub hintB_sh (hintA_sh.const_mul (w b)),
            intervalIntegral.integral_const_mul, ← hBm_abs, ← hAm_abs, mul_comm (w b)]
  have hhi' : |blockB d σ u0hat t x m| < |blockA u0hat x m| * w a := by
    refine sub_pos.mp ?_
    calc 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
          (w a * u0hat (η + (m : ℝ) / (2 * x)) -
            w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x))) *
            Real.cos (2 * Real.pi * x * η) := h_hi
      _ = ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
          w a * (u0hat (η + (m : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η)) -
            w (η + (m : ℝ) / (2 * x)) * u0hat (η + (m : ℝ) / (2 * x)) *
              Real.cos (2 * Real.pi * x * η) := by
          congr 1; funext η; ring
      _ = |blockA u0hat x m| * w a - |blockB d σ u0hat t x m| := by
          rw [intervalIntegral.integral_sub (hintA_sh.const_mul (w a)) hintB_sh,
            intervalIntegral.integral_const_mul, ← hBm_abs, ← hAm_abs, mul_comm (w a)]
  simp only [w, a, b, hm_def, Int.cast_abs] at hlo' hhi' ⊢
  exact ⟨hlo', hhi'⟩

/-- Two-sided bound on `|B_0|` (`0 < d, σ, t, x`, `IsSpectrumH2At`):
`|A_0| * exp (t * (d * Ĵ_σ(1/(4x)) - 1)) < |B_0| < |A_0| * exp ((d - 1) * t)`. -/
theorem blockB_zero_two_sided {d σ t x : ℝ} (hd : 0 < d) (hσ : 0 < σ) (ht : 0 < t)
    (hx : 0 < x) {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀) :
    |blockA u0hat x 0| *
        Real.exp (t * (d * (kernelFourier (centeredNormal σ) (1 / (4 * x))).re - 1)) <
      |blockB d σ u0hat t x 0| ∧
    |blockB d σ u0hat t x 0| < |blockA u0hat x 0| * Real.exp ((d - 1) * t) := by
  let w : ℝ → ℝ := fun ξ ↦
    Real.exp (t * (d * (kernelFourier (centeredNormal σ) ξ).re - 1))
  have hrew : ∀ ξ : ℝ, realEvolvedSpectrum d σ u0hat t ξ = w ξ * u0hat ξ := fun ξ ↦ by
    simp only [w, realEvolvedSpectrum_def, kernelFourier_centeredNormal hσ ξ, ofReal_re]
  have hw_even : ∀ ξ : ℝ, w (-ξ) = w ξ := fun ξ ↦ by
    simp only [w, kernelFourier_centeredNormal hσ, ofReal_re, neg_sq]
  have hw_zero : w 0 = Real.exp ((d - 1) * t) := by
    simp only [w, (isKernelH1_centeredNormal hσ).kernelFourier_zero, one_re]
    congr 1; ring
  have hA0_abs : |blockA u0hat x 0| =
      ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)), u0hat η * Real.cos (2 * Real.pi * x * η) := by
    rw [abs_blockA_eq hu hx 0, blockA_def]; simp [Int.cast_zero, neg_div]
  have hB0_abs : |blockB d σ u0hat t x 0| =
      ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
        w η * u0hat η * Real.cos (2 * Real.pi * x * η) := by
    rw [abs_blockB_eq d hσ hu t hx 0, blockB_def]; simp_rw [hrew]; simp [Int.cast_zero, neg_div]
  have hintA : IntervalIntegrable (fun η ↦ u0hat η * Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)) :=
    (integrable_u0hat_mul_cos hu.2.2.2.1 x).intervalIntegrable
  have hintB : IntervalIntegrable (fun η ↦ w η * u0hat η * Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)) := by
    simpa only [← hrew] using (integrable_evolved_mul_cos d hσ hu.2.2.2.1 t x).intervalIntegrable
  have hB_int : Integrable (fun η ↦ w η * u0hat η) :=
    (integrable_realEvolvedSpectrum d hσ hu.2.2.2.1 t).congr (Eventually.of_forall fun η ↦ hrew η)
  have hw_anti := evolvedWeight_strictAntiOn hd hσ ht
  have h_lo : 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
      (w η * u0hat η - w (1 / (4 * x)) * u0hat η) * Real.cos (2 * Real.pi * x * η) := by
    refine integral_symm_cos_pos hx
      (integrable_u0hat_mul_cos (hB_int.sub (hu.2.2.2.1.const_mul (w (1 / (4 * x)))))
        x).intervalIntegrable
      (fun η hη ↦ ?_) (fun η hη ↦ ?_)
    · have hw_lt : w (1 / (4 * x)) < w η := by
        have hlt := hw_anti (mem_Ici.mpr (abs_nonneg η)) (mem_Ici.mpr (by positivity))
          (abs_lt.mpr hη)
        change w (1 / (4 * x)) < w |η| at hlt
        rcases le_or_gt 0 η with h | h
        · rwa [abs_of_nonneg h] at hlt
        · rwa [abs_of_neg h, hw_even] at hlt
      rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr hw_lt.le) (hu.1 η)
    · have hw_lt := hw_anti (mem_Ici.mpr hη.1.le) (mem_Ici.mpr (by positivity)) hη.2
      rw [← sub_mul]; exact mul_pos (sub_pos.mpr hw_lt) (hu.pos_of_pos hη.1)
  have h_hi : 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
      (w 0 * u0hat η - w η * u0hat η) * Real.cos (2 * Real.pi * x * η) := by
    refine integral_symm_cos_pos hx
      (integrable_u0hat_mul_cos ((hu.2.2.2.1.const_mul (w 0)).sub hB_int) x).intervalIntegrable
      (fun η _ ↦ ?_) (fun η hη ↦ ?_)
    · have hw_le : w η ≤ w 0 := by
        have h := hw_anti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg η))
          (abs_nonneg η)
        change w |η| ≤ w 0 at h
        rcases le_or_gt 0 η with h0 | h0
        · rwa [abs_of_nonneg h0] at h
        · rwa [abs_of_neg h0, hw_even] at h
      rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr hw_le) (hu.1 η)
    · have hw_lt := hw_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hη.1.le) hη.1
      rw [← sub_mul]; exact mul_pos (sub_pos.mpr hw_lt) (hu.pos_of_pos hη.1)
  refine ⟨sub_pos.mp ?_, sub_pos.mp ?_⟩
  · calc 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
          (w η * u0hat η - w (1 / (4 * x)) * u0hat η) * Real.cos (2 * Real.pi * x * η) := h_lo
      _ = ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
          w η * u0hat η * Real.cos (2 * Real.pi * x * η) -
            w (1 / (4 * x)) * (u0hat η * Real.cos (2 * Real.pi * x * η)) := by
          congr 1; funext η; ring
      _ = |blockB d σ u0hat t x 0| - |blockA u0hat x 0| * w (1 / (4 * x)) := by
          rw [intervalIntegral.integral_sub hintB (hintA.const_mul (w (1 / (4 * x)))),
            intervalIntegral.integral_const_mul, ← hB0_abs, ← hA0_abs, mul_comm (w _)]
  · calc 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
          (w 0 * u0hat η - w η * u0hat η) * Real.cos (2 * Real.pi * x * η) := h_hi
      _ = ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
          w 0 * (u0hat η * Real.cos (2 * Real.pi * x * η)) -
            w η * u0hat η * Real.cos (2 * Real.pi * x * η) := by
          congr 1; funext η; ring
      _ = |blockA u0hat x 0| * Real.exp ((d - 1) * t) - |blockB d σ u0hat t x 0| := by
          rw [intervalIntegral.integral_sub (hintA.const_mul (w 0)) hintB,
            intervalIntegral.integral_const_mul, ← hB0_abs, ← hA0_abs, mul_comm (w 0), hw_zero]

private lemma abs_lt_abs_add_half_inv {x η : ℝ} (hx : 0 < x)
    (hη : η ∈ Ioo (-(1 / (4 * x))) (1 / (4 * x))) :
    |η| < |η + 1 / (2 * x)| := by
  have h2 : 1 / (2 * x) = 2 * (1 / (4 * x)) := by field_simp [hx.ne']; ring
  have hpos : 0 < η + 1 / (2 * x) := by
    linarith [hη.1, h2, show (0 : ℝ) < 1 / (4 * x) by positivity]
  rw [abs_of_pos hpos, abs_lt]
  constructor <;> linarith [hη.1, h2, show (0 : ℝ) < 1 / (2 * x) by positivity]

/-- General strict monotonicity step for block magnitudes `|∫_{(2k-1)/(4x)}^{(2k+1)/(4x)} f cos|`
for any nonnegative even `f ∈ L¹(ℝ)` strictly radially decreasing on `(0, ∞)`. -/
private lemma abs_block_strictAnti {f : ℝ → ℝ} (hf_nn : ∀ ξ, 0 ≤ f ξ)
    (hf_even : ∀ ξ, f (-ξ) = f ξ) (hf_anti : StrictAntiOn f (Ioi 0))
    (hf_int : Integrable f) {x : ℝ} (hx : 0 < x) :
    StrictAnti (fun n : ℕ ↦
      |∫ ξ in (((2 * (n : ℝ) - 1) / (4 * x)))..(((2 * (n : ℝ) + 1) / (4 * x))),
        f ξ * Real.cos (2 * Real.pi * x * ξ)|) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hf_pos : ∀ {ξ : ℝ}, ξ ≠ 0 → 0 < f ξ := fun {ξ} hξ ↦ by
    have hev : f ξ = f |ξ| := by
      rcases le_or_gt 0 ξ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hf_even]
    rw [hev]
    exact lt_of_le_of_lt (hf_nn (|ξ| + 1))
      (hf_anti (mem_Ioi.mpr (abs_pos.mpr hξ)) (mem_Ioi.mpr (by positivity)) (lt_add_one _))
  have hf_anti_abs : ∀ {a b : ℝ}, a ≠ 0 → |a| < |b| → f b < f a := fun {a b} ha hlt ↦ by
    have hev : ∀ z : ℝ, f z = f |z| := fun z ↦ by
      rcases le_or_gt 0 z with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hf_even]
    rw [hev a, hev b]
    exact hf_anti (abs_pos.mpr ha) (lt_trans (abs_pos.mpr ha) hlt) hlt
  have hsh (m : ℕ) :
      |∫ ξ in (((2 * ((m : ℕ) : ℝ) - 1) / (4 * x)))..(((2 * ((m : ℕ) : ℝ) + 1) / (4 * x))),
        f ξ * Real.cos (2 * Real.pi * x * ξ)| =
      ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
        f (η + (m : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η) := by
    have hm := integral_block_shift (f := f) hx (m : ℤ)
    simp only [Int.cast_natCast] at hm
    rw [hm, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hint_sh : IntervalIntegrable (fun η ↦
        f (η + (m : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η)) volume
        (-(1 / (4 * x))) (1 / (4 * x)) :=
      (integrable_u0hat_mul_cos (hf_int.comp_add_right ((m : ℝ) / (2 * x))) x).intervalIntegrable
    refine abs_of_pos (integral_symm_cos_pos hx hint_sh (fun η _ ↦ hf_nn _) fun η hη ↦ ?_)
    exact hf_pos (by linarith [hη.1, show (0 : ℝ) ≤ (m : ℝ) / (2 * x) by positivity])
  rw [hsh (n + 1), hsh n]
  simp only [Nat.cast_add, Nat.cast_one]
  have hint_n1 : IntervalIntegrable (fun η ↦
      f (η + (n + 1 : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)) :=
    (integrable_u0hat_mul_cos
      (hf_int.comp_add_right ((n + 1 : ℝ) / (2 * x))) x).intervalIntegrable
  have hint_n : IntervalIntegrable (fun η ↦
      f (η + (n : ℝ) / (2 * x)) * Real.cos (2 * Real.pi * x * η)) volume
      (-(1 / (4 * x))) (1 / (4 * x)) :=
    (integrable_u0hat_mul_cos (hf_int.comp_add_right ((n : ℝ) / (2 * x))) x).intervalIntegrable
  rw [← sub_pos, ← intervalIntegral.integral_sub hint_n hint_n1]
  have hdiff : 0 < ∫ η in (-(1 / (4 * x)))..(1 / (4 * x)),
      (f (η + (n : ℝ) / (2 * x)) - f (η + (n + 1 : ℝ) / (2 * x))) *
        Real.cos (2 * Real.pi * x * η) := by
    have hdiff_int : Integrable (fun η ↦
        f (η + (n : ℝ) / (2 * x)) - f (η + (n + 1 : ℝ) / (2 * x))) :=
      (hf_int.comp_add_right ((n : ℝ) / (2 * x))).sub
        (hf_int.comp_add_right ((n + 1 : ℝ) / (2 * x)))
    refine integral_symm_cos_pos_ae hx (integrable_u0hat_mul_cos hdiff_int x).intervalIntegrable
      ?_ ?_
    · intro η hη hη0
      have hz : η + (n : ℝ) / (2 * x) ≠ 0 := by
        rcases n with _ | m
        · simpa using hη0
        · have h1 : (1 : ℝ) / (2 * x) ≤ ((m + 1 : ℕ) : ℝ) / (2 * x) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) (by positivity)
          have h2 : -(1 / (4 * x)) + 1 / (2 * x) = 1 / (4 * x) := by field_simp [hx.ne']; ring
          have hpos_v : 0 < η + ((m + 1 : ℕ) : ℝ) / (2 * x) := by
            linarith [hη.1, show (0 : ℝ) < 1 / (4 * x) by positivity]
          simpa using hpos_v.ne'
      have hlt : |η + (n : ℝ) / (2 * x)| < |η + (n + 1 : ℝ) / (2 * x)| := by
        rcases n with _ | m
        · simpa using abs_lt_abs_add_half_inv hx hη
        · have h1 : (1 : ℝ) / (2 * x) ≤ ((m + 1 : ℕ) : ℝ) / (2 * x) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) (by positivity)
          have h2 : -(1 / (4 * x)) + 1 / (2 * x) = 1 / (4 * x) := by field_simp [hx.ne']; ring
          have hlo : 0 < η + ((m + 1 : ℕ) : ℝ) / (2 * x) := by
            linarith [hη.1, show (0 : ℝ) < 1 / (4 * x) by positivity]
          have hhi : η + ((m + 1 : ℕ) : ℝ) / (2 * x) <
              η + ((m + 1 : ℕ) + 1 : ℝ) / (2 * x) := by
            rw [add_lt_add_iff_left]
            exact div_lt_div_of_pos_right (by linarith) (by positivity)
          rw [abs_of_pos hlo, abs_of_pos (hlo.trans hhi)]
          exact hhi
      exact sub_nonneg.mpr (hf_anti_abs hz hlt).le
    · intro η hη
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) / (2 * x) := by positivity
      have hlo : 0 < η + (n : ℝ) / (2 * x) := by linarith [hη.1]
      have hhi : η + (n : ℝ) / (2 * x) < η + (n + 1 : ℝ) / (2 * x) := by
        rw [add_lt_add_iff_left]
        exact div_lt_div_of_pos_right (by linarith) (by positivity)
      have hlt : |η + (n : ℝ) / (2 * x)| < |η + (n + 1 : ℝ) / (2 * x)| := by
        rw [abs_of_pos hlo, abs_of_pos (hlo.trans hhi)]
        exact hhi
      exact sub_pos.mpr (hf_anti_abs hlo.ne' hlt)
  convert hdiff using 2
  funext η; ring

/-- Strict antitone decay of `|A_k|` on `ℕ` for `x > 0` under `IsSpectrumH2At`. -/
theorem abs_blockA_strictAnti {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀)
    {x : ℝ} (hx : 0 < x) :
    StrictAnti (fun n : ℕ ↦ |blockA u0hat x n|) :=
  abs_block_strictAnti hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hx

/-- Strict antitone decay of `|B_k|` on `ℕ` when `0 < d, σ, t, x` under `IsSpectrumH2At`. -/
theorem abs_blockB_strictAnti {d σ t x : ℝ} (hd : 0 < d) (hσ : 0 < σ) (ht : 0 < t)
    (hx : 0 < x) {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀) :
    StrictAnti (fun n : ℕ ↦ |blockB d σ u0hat t x n|) :=
  abs_block_strictAnti (realEvolvedSpectrum_nonneg d σ hu.1 t)
    (realEvolvedSpectrum_neg d σ hu.2.1 t)
    (realEvolvedSpectrum_strictAntiOn hd hσ ht hu.1 hu.2.2.1)
    (integrable_realEvolvedSpectrum d hσ hu.2.2.2.1 t) hx

/-! ### Absolute Summability and Folded Alternating Series `C_n` -/

private lemma block_partition_disjoint (x : ℝ) (hx : 0 < x) :
    Pairwise fun k₁ k₂ : ℤ ↦
      Disjoint (Ioc (-(1 / (4 * x)) + k₁ * (1 / (2 * x)))
          (-(1 / (4 * x)) + (k₁ + 1) * (1 / (2 * x))))
        (Ioc (-(1 / (4 * x)) + k₂ * (1 / (2 * x)))
          (-(1 / (4 * x)) + (k₂ + 1) * (1 / (2 * x)))) := by
  intro k₁ k₂ hne
  wlog hlt : k₁ < k₂
  · exact (this x hx hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  refine Set.disjoint_iff.mpr fun ξ ⟨hξ₁, hξ₂⟩ ↦ ?_
  have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  have hle : -(1 / (4 * x)) + ((k₁ : ℝ) + 1) * (1 / (2 * x)) ≤
      -(1 / (4 * x)) + (k₂ : ℝ) * (1 / (2 * x)) := by
    have hh : (0 : ℝ) ≤ 1 / (2 * x) := by positivity
    gcongr
  linarith [hξ₁.2, hξ₂.1]

private lemma block_partition_iUnion (x : ℝ) (hx : 0 < x) :
    (⋃ k : ℤ, Ioc (-(1 / (4 * x)) + k * (1 / (2 * x)))
      (-(1 / (4 * x)) + (k + 1) * (1 / (2 * x)))) = univ := by
  let a : ℝ := -(1 / (4 * x))
  let h : ℝ := 1 / (2 * x)
  have hh : 0 < h := by positivity
  ext ξ
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨⌈(ξ - a) / h⌉ - 1, ?_⟩
  have hlt := (mul_lt_mul_of_pos_right (by linarith [Int.ceil_lt_add_one ((ξ - a) / h)] :
    (↑⌈(ξ - a) / h⌉ - 1 : ℝ) < (ξ - a) / h) hh)
  have hle := (mul_le_mul_of_nonneg_right (by linarith [Int.le_ceil ((ξ - a) / h)] :
    (ξ - a) / h ≤ ↑⌈(ξ - a) / h⌉ - 1 + 1) hh.le)
  rw [div_mul_cancel₀ _ hh.ne'] at hlt hle
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- The partition of `ℝ` into half-open blocks `Ioc ((2k - 1)/(4x)) ((2k + 1)/(4x))` for `k : ℤ`
is pairwise disjoint and covers `ℝ`, yielding `HasSum (blockB ...)` to the real cosine integral
of `nonlocalEvolutionSol` when `0 < σ`, `0 < x`, and `u0hat` is even and integrable. -/
theorem hasSum_blockB (d : ℝ) {σ : ℝ} (hσ : 0 < σ) {u0hat : ℝ → ℝ} (hu0 : Integrable u0hat)
    (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (blockB d σ u0hat t x)
      (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x).re := by
  rw [nonlocalEvolutionSol_centeredNormal_eq_cos_integral d hσ hu0 heven t x, ofReal_re]
  have hint := integrable_evolved_mul_cos d hσ hu0 t x
  have hend (k : ℤ) :
      -(1 / (4 * x)) + (k : ℝ) * (1 / (2 * x)) = (2 * (k : ℝ) - 1) / (4 * x) ∧
      -(1 / (4 * x)) + ((k : ℝ) + 1) * (1 / (2 * x)) = (2 * (k : ℝ) + 1) / (4 * x) := by
    constructor <;> · field_simp [hx.ne']; ring
  have hsum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc)
    (block_partition_disjoint x hx) hint.integrableOn
  rw [block_partition_iUnion x hx, setIntegral_univ] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [blockB_def]
  have hle : ((2 * (k : ℝ) - 1) / (4 * x)) ≤ ((2 * (k : ℝ) + 1) / (4 * x)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [intervalIntegral.integral_of_le hle, ← (hend k).1, ← (hend k).2]

/-- Absolute summability of `blockB` on `ℤ` for `σ > 0`, `x > 0`, and integrable `u0hat`. -/
theorem summable_norm_blockB (d : ℝ) {σ : ℝ} (hσ : 0 < σ) {u0hat : ℝ → ℝ} (hu0 : Integrable u0hat)
    (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℤ ↦ |blockB d σ u0hat t x k|) := by
  have hint := integrable_realEvolvedSpectrum d hσ hu0 t
  have hsum_abs := (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc)
    (block_partition_disjoint x hx) hint.norm.integrableOn).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hsum_abs
  rw [blockB_def]
  have hle : ((2 * (k : ℝ) - 1) / (4 * x)) ≤ ((2 * (k : ℝ) + 1) / (4 * x)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hend :
      -(1 / (4 * x)) + (k : ℝ) * (1 / (2 * x)) = (2 * (k : ℝ) - 1) / (4 * x) ∧
      -(1 / (4 * x)) + ((k : ℝ) + 1) * (1 / (2 * x)) = (2 * (k : ℝ) + 1) / (4 * x) := by
    constructor <;> · field_simp [hx.ne']; ring
  rw [intervalIntegral.integral_of_le hle, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm
    (fun ξ ↦ realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ))).trans ?_
  rw [← hend.1, ← hend.2]
  refine setIntegral_mono_on ?_ hint.norm.integrableOn measurableSet_Ioc fun ξ _ ↦ ?_
  · exact (integrable_evolved_mul_cos d hσ hu0 t x).norm.integrableOn
  · simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Folded series `HasSum (blockC d σ u0hat t x) (u(t, x).re)` on `ℕ`. -/
theorem hasSum_blockC (d : ℝ) {σ : ℝ} (hσ : 0 < σ) {u0hat : ℝ → ℝ} (hu0 : Integrable u0hat)
    (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (blockC d σ u0hat t x)
      (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x).re := by
  have hB := hasSum_blockB d hσ hu0 heven t hx
  have hB_summable : Summable (blockB d σ u0hat t x) := hB.summable
  let posTerm : ℕ → ℝ := fun n ↦ blockB d σ u0hat t x (n + 1 : ℤ)
  let negTerm : ℕ → ℝ := fun n ↦ blockB d σ u0hat t x (-(n + 1 : ℤ))
  have hpos_sum : Summable posTerm :=
    hB_summable.comp_injective (fun _ _ h ↦ by lia)
  have hneg_sum : Summable negTerm :=
    hB_summable.comp_injective (fun _ _ h ↦ by lia)
  have hsplit := tsum_of_add_one_of_neg_add_one hpos_sum hneg_sum
  have hsum_C : HasSum (blockC d σ u0hat t x)
      ((∑' n : ℕ, (posTerm n + negTerm n)) + blockB d σ u0hat t x 0) := by
    have hshift : HasSum (fun n : ℕ ↦ blockC d σ u0hat t x (n + 1))
        (∑' n : ℕ, (posTerm n + negTerm n)) := by
      simpa only [blockC_succ, Nat.cast_add, Nat.cast_one] using (hpos_sum.add hneg_sum).hasSum
    simpa only [Finset.sum_range_one, blockC_zero] using (hasSum_nat_add_iff 1).mp hshift
  have h_rhs : (∑' n : ℕ, (posTerm n + negTerm n)) + blockB d σ u0hat t x 0 =
      (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x).re := by
    rw [← hB.tsum_eq, hsplit, hpos_sum.tsum_add hneg_sum]
    dsimp only [posTerm, negTerm]
    ring
  rwa [h_rhs] at hsum_C

/-- `IsSpectrumH2At u0hat x₀` implies `0 < blockA u0hat x₀ 0 / 2 + blockA u0hat x₀ 1`, i.e.
`0 < blockA u0hat x₀ 0 + 2 * blockA u0hat x₀ 1`. -/
theorem blockA_zero_add_two_mul_one_pos {u0hat : ℝ → ℝ} {x₀ : ℝ} (hu : IsSpectrumH2At u0hat x₀) :
    0 < blockA u0hat x₀ 0 + 2 * blockA u0hat x₀ 1 := by
  have heven_int : ∫ ξ in (-(1 / (4 * x₀)))..(1 / (4 * x₀)),
      u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) =
      2 * ∫ ξ in (0 : ℝ)..(1 / (4 * x₀)), u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((integrable_u0hat_mul_cos hu.2.2.2.1 x₀).intervalIntegrable
        (a := -(1 / (4 * x₀))) (b := 0))
      ((integrable_u0hat_mul_cos hu.2.2.2.1 x₀).intervalIntegrable
        (a := 0) (b := 1 / (4 * x₀)))
    have hneg : ∫ ξ in (-(1 / (4 * x₀)))..0, u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) =
        ∫ ξ in (0 : ℝ)..(1 / (4 * x₀)), u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (a := -(1 / (4 * x₀))) (b := 0)
        (fun ξ ↦ u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ))
      simp only [neg_zero, neg_neg] at hcomp
      have heq_f : (fun ξ : ℝ ↦ u0hat (-ξ) * Real.cos (2 * Real.pi * x₀ * (-ξ))) =
          fun ξ ↦ u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) := by
        funext ξ; rw [hu.2.1 ξ, mul_neg, Real.cos_neg]
      simp_rw [heq_f] at hcomp
      exact hcomp
    rw [← hsp, hneg, ← two_mul]
  have h0 : blockA u0hat x₀ 0 =
      2 * ∫ ξ in (0 : ℝ)..(1 / (4 * x₀)), u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) := by
    rw [blockA_def]
    simpa [Int.cast_zero, mul_zero, zero_sub, zero_add, neg_div] using heven_int
  have h1 : blockA u0hat x₀ 1 =
      ∫ ξ in (1 / (4 * x₀))..(3 / (4 * x₀)), u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) := by
    rw [blockA_def]
    norm_num
  have hadd : ∫ ξ in (0 : ℝ)..(3 / (4 * x₀)), u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) =
      (∫ ξ in (0 : ℝ)..(1 / (4 * x₀)), u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ)) +
      ∫ ξ in (1 / (4 * x₀))..(3 / (4 * x₀)), u0hat ξ * Real.cos (2 * Real.pi * x₀ * ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((integrable_u0hat_mul_cos hu.2.2.2.1 x₀).intervalIntegrable)
      ((integrable_u0hat_mul_cos hu.2.2.2.1 x₀).intervalIntegrable)).symm
  have hpos := hu.2.2.2.2
  rw [hadd] at hpos
  linarith

/-- Two-sided alternating-series estimate at `x > 0` (`0 < d, σ, t`, `IsSpectrumH2At u0hat x`):
`(A₀ + 2A₁) * exp(t * (d Ĵ_σ(1/(4x)) - 1)) < C₀ + C₁ < u(t, x).re < C₀ < A₀ * exp((d-1)t)`. -/
theorem leibniz_two_sided_estimate {d σ t x : ℝ} (hd : 0 < d) (hσ : 0 < σ) (ht : 0 < t)
    (hx : 0 < x) {u0hat : ℝ → ℝ} (hu : IsSpectrumH2At u0hat x) :
    (blockA u0hat x 0 + 2 * blockA u0hat x 1) *
        Real.exp (t * (d * (kernelFourier (centeredNormal σ) (1 / (4 * x))).re - 1)) <
      blockC d σ u0hat t x 0 + blockC d σ u0hat t x 1 ∧
    blockC d σ u0hat t x 0 + blockC d σ u0hat t x 1 <
      (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x).re ∧
    (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x).re <
      blockC d σ u0hat t x 0 ∧
    blockC d σ u0hat t x 0 < blockA u0hat x 0 * Real.exp ((d - 1) * t) := by
  have hB := hasSum_blockB d hσ hu.2.2.2.1 hu.2.1 t hx
  let aPos : ℕ → ℝ := fun n ↦ |blockB d σ u0hat t x ((n : ℕ) : ℤ)|
  have haPos_strictAnti : StrictAnti aPos := abs_blockB_strictAnti hd hσ ht hx hu
  have hB_summable : Summable (blockB d σ u0hat t x) := hB.summable
  have hPos_sum : Summable (fun n : ℕ ↦ blockB d σ u0hat t x (n : ℤ)) :=
    hB_summable.comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
  have hPos_alt : (fun n : ℕ ↦ (-1 : ℝ) ^ n * aPos n) =
      fun n : ℕ ↦ blockB d σ u0hat t x (n : ℤ) := by
    funext n
    have h := abs_blockB_eq d hσ hu t hx (n : ℤ)
    simp only [zpow_natCast] at h
    dsimp only [aPos]
    rw [h, ← mul_assoc, ← mul_pow]
    norm_num
  have hTail_sum : Summable (fun m : ℕ ↦ blockB d σ u0hat t x ((m + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr hPos_sum
  have hTail_alt : (fun m : ℕ ↦ (-1 : ℝ) ^ m * aPos (m + 1)) =
      fun m : ℕ ↦ -(blockB d σ u0hat t x ((m + 1 : ℕ) : ℤ)) := by
    funext m
    have h := congrFun hPos_alt (m + 1)
    rw [pow_succ'] at h
    linarith
  let Stail : ℝ := ∑' m : ℕ, blockB d σ u0hat t x ((m + 1 : ℕ) : ℤ)
  have hTail_tend : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * aPos (m + 1)) atTop (𝓝 (-Stail)) := by
    rw [hTail_alt]
    simpa only [Finset.sum_neg_distrib] using hTail_sum.tendsto_sum_tsum_nat.neg
  have haTail_anti : Antitone (fun m : ℕ ↦ aPos (m + 1)) :=
    fun _ _ h ↦ haPos_strictAnti.antitone (by lia)
  have h_leib_hi_3 : ∑ m ∈ Finset.range (2 * 1), (-1 : ℝ) ^ m * aPos (m + 1) ≤ -Stail :=
    haTail_anti.alternating_series_le_tendsto hTail_tend 1
  have h_leib_lo_4 : -Stail ≤ ∑ m ∈ Finset.range (2 * 1 + 1), (-1 : ℝ) ^ m * aPos (m + 1) :=
    haTail_anti.tendsto_le_alternating_series hTail_tend 1
  simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, pow_two, one_mul, neg_one_mul] at h_leib_hi_3 h_leib_lo_4
  have haPos_1 : aPos 1 = -blockB d σ u0hat t x 1 := by
    have h1 := congrFun hPos_alt 1
    simp only [Nat.cast_one, pow_one, neg_one_mul] at h1
    linarith
  have haPos_2 : aPos 2 = blockB d σ u0hat t x 2 := by
    have h2 := congrFun hPos_alt 2
    simp only [Nat.cast_ofNat, pow_two, neg_one_mul, neg_neg, one_mul] at h2
    exact h2
  have haPos_3 : aPos 3 = -blockB d σ u0hat t x 3 := by
    have h3 := congrFun hPos_alt 3
    simp only [Nat.cast_ofNat, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul] at h3
    linarith
  have hStail_lt0 : Stail < 0 := by
    have hgap : aPos 2 < aPos 1 := haPos_strictAnti (by decide)
    linarith
  have hB1_lt_Stail : blockB d σ u0hat t x 1 < Stail := by
    have hgap : aPos 3 < aPos 2 := haPos_strictAnti (by decide)
    linarith
  have hsplit : (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x).re =
      blockB d σ u0hat t x 0 + 2 * Stail := by
    rw [← hB.tsum_eq]
    have hpos_z : Summable (fun n : ℕ ↦ blockB d σ u0hat t x (n + 1 : ℤ)) :=
      hB_summable.comp_injective (fun _ _ h ↦ by lia)
    have hneg_z : Summable (fun n : ℕ ↦ blockB d σ u0hat t x (-(n + 1 : ℤ))) :=
      hB_summable.comp_injective (fun _ _ h ↦ by lia)
    have hts := tsum_of_add_one_of_neg_add_one hpos_z hneg_z
    have hpos_eq : (∑' n : ℕ, blockB d σ u0hat t x (n + 1 : ℤ)) = Stail := rfl
    have hneg_eq : (∑' n : ℕ, blockB d σ u0hat t x (-(n + 1 : ℤ))) = Stail := by
      congr 1; funext n
      exact blockB_neg d σ hu.2.1 t x _
    rw [hts, hpos_eq, hneg_eq]
    ring
  have hC0_eq : blockC d σ u0hat t x 0 = blockB d σ u0hat t x 0 := rfl
  have hC1_eq : blockC d σ u0hat t x 1 = 2 * blockB d σ u0hat t x 1 := by
    rw [blockC_succ]
    simp only [Nat.zero_add, Nat.cast_one]
    rw [blockB_neg d σ hu.2.1 t x 1]
    ring
  have h5 := blockB_two_sided hd hσ ht hx hu (k := 1) le_rfl
  have h6 := blockB_zero_two_sided hd hσ ht hx hu
  have hA0_pos : 0 < blockA u0hat x 0 := by simpa using blockA_alternating_sign_pos hu hx 0
  have hA1_neg : blockA u0hat x 1 < 0 := by
    have h := blockA_alternating_sign_pos hu hx 1
    simpa using h
  have hB0_pos : 0 < blockB d σ u0hat t x 0 := by
    simpa using blockB_alternating_sign_pos d hσ hu t hx 0
  have hB1_neg : blockB d σ u0hat t x 1 < 0 := by
    have h := blockB_alternating_sign_pos d hσ hu t hx 1
    simpa using h
  rw [abs_of_pos hA0_pos, abs_of_pos hB0_pos] at h6
  rw [abs_of_neg hA1_neg, abs_of_neg hB1_neg] at h5
  have h52 := h5.2
  rw [show (2 * (|(1 : ℤ)| : ℝ) - 1) / (4 * x) = 1 / (4 * x) by norm_num] at h52
  have h51 : -blockB d σ u0hat t x 1 < -blockA u0hat x 1 *
      Real.exp (t * (d * (kernelFourier (centeredNormal σ) (1 / (4 * x))).re - 1)) := by
    simpa only [neg_mul] using h52
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hC0_eq, hC1_eq]
    linarith [h6.1, h51]
  · rw [hsplit, hC0_eq, hC1_eq]
    linarith
  · rw [hsplit, hC0_eq]
    linarith
  · rw [hC0_eq]
    exact h6.2

/-- Near-origin uniform lower bound on `[0, x₀)` for `nonlocalEvolutionSol d (centeredNormal σ)`:
when `0 < d, σ, x₀`, `0 ≤ t`, and `u0hat ≥ 0` is even, integrable, and satisfies
`∫_{-1/(8 x₀)}^{1/(8 x₀)} u0hat ≥ (3/4) ∫ u0hat`, every `0 ≤ x < x₀` obeys
`((3√2 - 2)/8) (∫ u0hat) * exp (t * (d Ĵ_σ(1/(8 x₀)) - 1)) ≤ u(t, x).re`. -/
theorem near_origin_lower_bound {d σ t x₀ : ℝ} (hd : 0 < d) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hx₀ : 0 < x₀) {u0hat : ℝ → ℝ} (hnn : ∀ ξ, 0 ≤ u0hat ξ)
    (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ) (hu0 : Integrable u0hat)
    (hmass : (3 / 4 : ℝ) * (∫ ξ, u0hat ξ) ≤
      ∫ ξ in (-(1 / (8 * x₀)))..(1 / (8 * x₀)), u0hat ξ)
    {x : ℝ} (hx_nn : 0 ≤ x) (hx_lt : x < x₀) :
    ((3 * Real.sqrt 2 - 2) / 8) * (∫ ξ, u0hat ξ) *
        Real.exp (t * (d * (kernelFourier (centeredNormal σ) (1 / (8 * x₀))).re - 1)) ≤
      (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x).re := by
  rw [nonlocalEvolutionSol_centeredNormal_eq_cos_integral d hσ hu0 heven t x, ofReal_re]
  set r : ℝ := 1 / (8 * x₀) with hr_def
  have hr_pos : 0 < r := by positivity
  set E : Set ℝ := Icc (-r) r
  have hE_meas : MeasurableSet E := measurableSet_Icc
  have hI_int := integrable_evolved_mul_cos d hσ hu0 t x
  have hsplit := integral_add_compl hE_meas hI_int
  have hI_eq : ∫ ξ : ℝ, realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) =
      (∫ ξ in E, realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ)) +
      ∫ ξ in Eᶜ, realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) := hsplit.symm
  rw [hI_eq]
  set c₈ : ℝ := Real.exp (t * (d * (kernelFourier (centeredNormal σ) r).re - 1)) with hc₈_def
  have hc₈_eq : c₈ = Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * r ^ 2) - 1)) := by
    simp only [c₈, kernelFourier_centeredNormal hσ, ofReal_re]
  have hE_cos : ∀ ξ ∈ E, Real.sqrt 2 / 2 ≤ Real.cos (2 * Real.pi * x * ξ) := by
    intro ξ hξ
    have habs : |2 * Real.pi * x * ξ| ≤ Real.pi / 4 := by
      have h1 : |ξ| ≤ r := abs_le.mpr hξ
      have h2 : 2 * Real.pi * x * |ξ| ≤ 2 * Real.pi * x₀ * r := by
        have h_eq : 2 * Real.pi * x * |ξ| ≤ 2 * Real.pi * x₀ * |ξ| := by gcongr
        have h_eq2 : 2 * Real.pi * x₀ * |ξ| ≤ 2 * Real.pi * x₀ * r := by gcongr
        linarith
      have h3 : 2 * Real.pi * x₀ * r = Real.pi / 4 := by
        dsimp only [r]; field_simp [hx₀.ne']; ring
      have h_norm : |2 * Real.pi * x * ξ| = 2 * Real.pi * x * |ξ| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * x)]
      linarith
    have hcos_eq : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    rw [← hcos_eq, ← Real.cos_abs (2 * Real.pi * x * ξ)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
  have hE_exp : ∀ ξ ∈ E, c₈ ≤
      Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) := by
    intro ξ hξ
    rw [hc₈_eq, Real.exp_le_exp]
    have hsq : ξ ^ 2 ≤ r ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact abs_le.mpr hξ)
    have hpi : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
    have hexp : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * r ^ 2) ≤
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) := by
      rw [Real.exp_le_exp]; nlinarith
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht
  have hEc_exp : ∀ ξ ∈ Eᶜ,
      Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) ≤ c₈ := by
    intro ξ hξ
    rw [hc₈_eq, Real.exp_le_exp]
    have hgt : r < |ξ| := by
      by_contra hle
      push Not at hle
      exact hξ (abs_le.mp hle)
    have hsq : r ^ 2 ≤ ξ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact hgt.le)
    have hpi : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
    have hexp : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) ≤
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * r ^ 2) := by
      rw [Real.exp_le_exp]; nlinarith
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht
  have h_in_lb : (Real.sqrt 2 / 2 * c₈) * ∫ ξ in E, u0hat ξ ≤
      ∫ ξ in E, realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hu0.integrableOn.const_mul _) hI_int.integrableOn hE_meas ?_
    intro ξ hξ
    rw [realEvolvedSpectrum_def]
    have h1 : c₈ * u0hat ξ ≤ realEvolvedSpectrum d σ u0hat t ξ := by
      rw [realEvolvedSpectrum_def]
      exact mul_le_mul_of_nonneg_right (hE_exp ξ hξ) (hnn ξ)
    have h2 : 0 ≤ realEvolvedSpectrum d σ u0hat t ξ := realEvolvedSpectrum_nonneg d σ hnn t ξ
    have h3 := mul_le_mul_of_nonneg_left (hE_cos ξ hξ) h2
    calc Real.sqrt 2 / 2 * c₈ * u0hat ξ
        = (c₈ * u0hat ξ) * (Real.sqrt 2 / 2) := by ring
      _ ≤ realEvolvedSpectrum d σ u0hat t ξ * (Real.sqrt 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) := h3
  have h_out_ub : -∫ ξ in Eᶜ, c₈ * u0hat ξ ≤
      ∫ ξ in Eᶜ, realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) := by
    rw [← integral_neg]
    refine setIntegral_mono_on (hu0.integrableOn.const_mul c₈).neg hI_int.integrableOn
      hE_meas.compl ?_
    intro ξ hξ
    have h1 : |realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ)| ≤
        c₈ * u0hat ξ := by
      rw [abs_mul, abs_of_nonneg (realEvolvedSpectrum_nonneg d σ hnn t ξ), realEvolvedSpectrum_def]
      calc Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) * u0hat ξ *
              |Real.cos (2 * Real.pi * x * ξ)|
          ≤ Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) * u0hat ξ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
              (mul_nonneg (Real.exp_pos _).le (hnn ξ))
        _ = Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) * u0hat ξ :=
            mul_one _
        _ ≤ c₈ * u0hat ξ := mul_le_mul_of_nonneg_right (hEc_exp ξ hξ) (hnn ξ)
    exact (abs_le.mp h1).1
  have hE_eq_int : ∫ ξ in E, u0hat ξ = ∫ ξ in (-r)..r, u0hat ξ := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hsplit_u0 := integral_add_compl hE_meas hu0
  have hEc_eq : ∫ ξ in Eᶜ, u0hat ξ = (∫ ξ, u0hat ξ) - ∫ ξ in E, u0hat ξ := by linarith
  have hE_ge : (3 / 4 : ℝ) * (∫ ξ, u0hat ξ) ≤ ∫ ξ in E, u0hat ξ := by
    rw [hE_eq_int]; exact hmass
  have hEc_le : ∫ ξ in Eᶜ, u0hat ξ ≤ (1 / 4 : ℝ) * ∫ ξ, u0hat ξ := by linarith
  have hc₈_pos : 0 < c₈ := Real.exp_pos _
  rw [integral_const_mul] at h_out_ub
  calc ((3 * Real.sqrt 2 - 2) / 8) * (∫ ξ, u0hat ξ) * c₈
      = (Real.sqrt 2 / 2 * c₈) * ((3 / 4 : ℝ) * ∫ ξ, u0hat ξ) -
          c₈ * ((1 / 4 : ℝ) * ∫ ξ, u0hat ξ) := by ring
    _ ≤ (Real.sqrt 2 / 2 * c₈) * (∫ ξ in E, u0hat ξ) - c₈ * (∫ ξ in Eᶜ, u0hat ξ) := by
        gcongr
    _ ≤ (∫ ξ in E, realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ)) +
          ∫ ξ in Eᶜ, realEvolvedSpectrum d σ u0hat t ξ * Real.cos (2 * Real.pi * x * ξ) := by
        linarith

/-- Existence of a small `x₀ > 0` capturing at least `3/4` of `‖u0hat‖_{L¹}`. -/
theorem exists_near_origin_mass {u0hat : ℝ → ℝ}
    (hu0 : Integrable u0hat) (hpos : 0 < ∫ ξ, u0hat ξ) :
    ∃ x₀ > 0, (3 / 4 : ℝ) * (∫ ξ, u0hat ξ) ≤
      ∫ ξ in (-(1 / (8 * x₀)))..(1 / (8 * x₀)), u0hat ξ := by
  have hlim : Tendsto (fun R : ℝ ↦ ∫ ξ in (-R)..R, u0hat ξ) atTop (𝓝 (∫ ξ, u0hat ξ)) :=
    intervalIntegral_tendsto_integral hu0 tendsto_neg_atTop_atBot tendsto_id
  have hlt : (3 / 4 : ℝ) * (∫ ξ, u0hat ξ) < ∫ ξ, u0hat ξ := by linarith
  have hev : ∀ᶠ R in atTop, (3 / 4 : ℝ) * (∫ ξ, u0hat ξ) < ∫ ξ in (-R)..R, u0hat ξ :=
    hlim.eventually (lt_mem_nhds hlt)
  rw [eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R := max R₀ 1 with hR_def
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1 / (8 * R), by positivity, ?_⟩
  have heq : 1 / (8 * (1 / (8 * R))) = R := by field_simp [hR_pos.ne']
  rw [heq]
  exact (hR₀ R (le_max_left _ _)).le

/-- Uniform sharpness under `IsSpectrumH2`: given `u0hat : ℝ → ℝ` satisfying `IsSpectrumH2`,
there exist fixed `g, h : ℝ → ℝ` strictly positive everywhere (determined only by `u0hat`) such
that for any `d > 0` and `ε > 0`, there exists `σ > 0` (`IsKernelH1 (centeredNormal σ)`) with
`∀ t > 0, ∀ x, g(x) * exp ((d - 1 - ε) * t) < ‖u(t, x)‖ < h(x) * exp ((d - 1) * t)`. -/
theorem sharpness_from_H2 {u0hat : ℝ → ℝ} (hu : IsSpectrumH2 u0hat) :
    ∃ (g h : ℝ → ℝ), (∀ x, 0 < g x) ∧ (∀ x, 0 < h x) ∧
      ∀ {d ε : ℝ}, 0 < d → 0 < ε →
        ∃ σ > 0, IsKernelH1 (centeredNormal σ) ∧
          ∀ t > 0, ∀ x : ℝ,
            g x * Real.exp ((d - 1 - ε) * t) <
              ‖nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x‖ ∧
            ‖nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x‖ <
              h x * Real.exp ((d - 1) * t) := by
  have hmass_pos : 0 < ∫ ξ, u0hat ξ := by
    have hA0 := blockA_alternating_sign_pos (hu.at one_pos) one_pos 0
    have hle : blockA u0hat 1 0 ≤ ∫ ξ, u0hat ξ := by
      rw [blockA_def,
        show (2 * ((0 : ℤ) : ℝ) - 1) / (4 * 1) = -(1 / 4 : ℝ) by norm_num,
        show (2 * ((0 : ℤ) : ℝ) + 1) / (4 * 1) = (1 / 4 : ℝ) by norm_num,
        intervalIntegral.integral_of_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4)]
      refine (setIntegral_mono_on (integrable_u0hat_mul_cos hu.2.2.2.1 1).integrableOn
        hu.2.2.2.1.integrableOn measurableSet_Ioc fun ξ _ ↦ ?_).trans
        (setIntegral_le_integral hu.2.2.2.1 (Eventually.of_forall hu.1))
      have : Real.cos (2 * Real.pi * 1 * ξ) ≤ 1 := Real.cos_le_one _
      nlinarith [hu.1 ξ]
    linarith
  obtain ⟨x₀, hx₀_pos, hmass⟩ := exists_near_origin_mass hu.2.2.2.1 hmass_pos
  set g : ℝ → ℝ := fun x ↦
    if |x| < x₀ then ((3 * Real.sqrt 2 - 2) / 8) * (∫ ξ, u0hat ξ)
    else blockA u0hat |x| 0 + 2 * blockA u0hat |x| 1
  set h : ℝ → ℝ := fun x ↦
    if x = 0 then ∫ ξ, u0hat ξ else blockA u0hat |x| 0
  have hc_pos : 0 < (3 * Real.sqrt 2 - 2) / 8 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦ by
    dsimp only [g]
    split_ifs with hx
    · exact mul_pos hc_pos hmass_pos
    · have hx_pos : 0 < |x| := lt_of_lt_of_le hx₀_pos (not_lt.mp hx)
      exact blockA_zero_add_two_mul_one_pos (hu.at hx_pos)
  have hh_pos : ∀ x : ℝ, 0 < h x := fun x ↦ by
    dsimp only [h]
    split_ifs with hx
    · exact hmass_pos
    · have hx_pos : 0 < |x| := abs_pos.mpr hx
      simpa using blockA_alternating_sign_pos (hu.at hx_pos) hx_pos 0
  refine ⟨g, h, hg_pos, hh_pos, fun {d ε} hd hε ↦ ?_⟩
  -- Choose `σ` at `ξ₀ := 1 / (4 * x₀)` so `1 - ε/d < Ĵ_σ(ξ₀)` covers both `1/(8*x₀)` and
  -- `1/(4*|x|)` for `|x| ≥ x₀`.
  set ξ₀ : ℝ := 1 / (4 * x₀)
  have hξ₀_ne : ξ₀ ≠ 0 := by positivity
  obtain ⟨σ, hσ_pos, hσ_gt⟩ : ∃ σ > 0,
      1 - ε / d < (kernelFourier (centeredNormal σ) ξ₀).re := by
    by_cases hεd : 1 ≤ ε / d
    · refine ⟨1, one_pos, ?_⟩
      rw [kernelFourier_centeredNormal one_pos, ofReal_re]
      exact lt_of_le_of_lt (sub_nonpos.mpr hεd) (Real.exp_pos _)
    · push Not at hεd
      have h1εd : 0 < 1 - ε / d := sub_pos.mpr hεd
      have hlog : Real.log (1 - ε / d) < 0 := Real.log_neg h1εd (by linarith [div_pos hε hd])
      set c : ℝ := -Real.log (1 - ε / d) / (4 * Real.pi ^ 2 * ξ₀ ^ 2)
      have hc_p : 0 < c := div_pos (neg_pos.mpr hlog) (by positivity)
      set σ : ℝ := Real.sqrt c
      refine ⟨σ, Real.sqrt_pos.mpr hc_p, ?_⟩
      rw [kernelFourier_centeredNormal (Real.sqrt_pos.mpr hc_p), ofReal_re, Real.sq_sqrt hc_p.le]
      have hexp : -2 * Real.pi ^ 2 * c * ξ₀ ^ 2 = Real.log (1 - ε / d) / 2 := by
        dsimp only [c]; field_simp [Real.pi_ne_zero, hξ₀_ne]; ring
      rw [hexp]
      have hl := Real.exp_lt_exp.mpr
        (by linarith : Real.log (1 - ε / d) < Real.log (1 - ε / d) / 2)
      rwa [Real.exp_log h1εd] at hl
  refine ⟨σ, hσ_pos, isKernelH1_centeredNormal hσ_pos, fun t ht x ↦ ?_⟩
  have hu_even : ∀ y, (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t y) =
      (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t |y|) := by
    intro y
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg hy, nonlocalEvolutionSol_centeredNormal_neg d hσ_pos hu.2.2.2.1 hu.2.1 t y]
  have hev_re_norm : ∀ y : ℝ,
      ‖nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t y‖ =
        |(nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t y).re| := by
    intro y
    rw [nonlocalEvolutionSol_centeredNormal_eq_cos_integral d hσ_pos hu.2.2.2.1 hu.2.1 t y,
      Complex.norm_real, Real.norm_eq_abs, ofReal_re]
  have hexp_ge_of_le : ∀ {η : ℝ}, |η| ≤ ξ₀ →
      Real.exp ((d - 1 - ε) * t) <
        Real.exp (t * (d * (kernelFourier (centeredNormal σ) η).re - 1)) := by
    intro η hη
    have hJ : 1 - ε / d < (kernelFourier (centeredNormal σ) η).re := by
      refine hσ_gt.trans_le ?_
      simp only [kernelFourier_centeredNormal hσ_pos, ofReal_re, Real.exp_le_exp]
      have hξ₀_pos : 0 < ξ₀ := by positivity
      have hsq : η ^ 2 ≤ ξ₀ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hξ₀_pos]; exact hη)
      have hpi : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
      nlinarith
    rw [Real.exp_lt_exp]
    have hmul : d - ε < d * (kernelFourier (centeredNormal σ) η).re := by
      have := mul_lt_mul_of_pos_left hJ hd
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hd.ne'] at this
      exact this
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hev_re_norm x, hu_even x]
    dsimp only [g]
    split_ifs with hx
    · have h1 := near_origin_lower_bound hd hσ_pos ht.le hx₀_pos hu.1 hu.2.1 hu.2.2.2.1 hmass
        (abs_nonneg x) hx
      have h2 := hexp_ge_of_le (η := 1 / (8 * x₀)) (by
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (8 * x₀))]
        dsimp only [ξ₀]
        linarith [show (0 : ℝ) < 1 / (8 * x₀) by positivity,
          show 1 / (4 * x₀) = 2 * (1 / (8 * x₀)) by field_simp [hx₀_pos.ne']; ring])
      have hprod : ((3 * Real.sqrt 2 - 2) / 8) * (∫ ξ, u0hat ξ) * Real.exp ((d - 1 - ε) * t) <
          ((3 * Real.sqrt 2 - 2) / 8) * (∫ ξ, u0hat ξ) *
            Real.exp (t * (d * (kernelFourier (centeredNormal σ) (1 / (8 * x₀))).re - 1)) :=
        mul_lt_mul_of_pos_left h2 (mul_pos hc_pos hmass_pos)
      calc ((3 * Real.sqrt 2 - 2) / 8) * (∫ ξ, u0hat ξ) * Real.exp ((d - 1 - ε) * t)
          < ((3 * Real.sqrt 2 - 2) / 8) * (∫ ξ, u0hat ξ) *
              Real.exp (t * (d * (kernelFourier (centeredNormal σ) (1 / (8 * x₀))).re - 1)) :=
            hprod
        _ ≤ (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t |x|).re := h1
        _ ≤ |(nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t |x|).re| :=
            le_abs_self _
    · have hx_pos : 0 < |x| := lt_of_lt_of_le hx₀_pos (not_lt.mp hx)
      have h7 := leibniz_two_sided_estimate hd hσ_pos ht hx_pos (hu.at hx_pos)
      have hA_pos : 0 < blockA u0hat |x| 0 + 2 * blockA u0hat |x| 1 :=
        blockA_zero_add_two_mul_one_pos (hu.at hx_pos)
      have h2 := hexp_ge_of_le (η := 1 / (4 * |x|)) (by
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * |x|))]
        dsimp only [ξ₀]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [not_lt.mp hx]))
      have h_lt_re : (blockA u0hat |x| 0 + 2 * blockA u0hat |x| 1) * Real.exp ((d - 1 - ε) * t) <
          (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t |x|).re := by
        calc (blockA u0hat |x| 0 + 2 * blockA u0hat |x| 1) * Real.exp ((d - 1 - ε) * t)
            < (blockA u0hat |x| 0 + 2 * blockA u0hat |x| 1) *
                Real.exp (t * (d * (kernelFourier (centeredNormal σ) (1 / (4 * |x|))).re - 1)) :=
              mul_lt_mul_of_pos_left h2 hA_pos
          _ < blockC d σ u0hat t |x| 0 + blockC d σ u0hat t |x| 1 := h7.1
          _ < (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t |x|).re :=
              h7.2.1
      exact h_lt_re.trans_le (le_abs_self _)
  · dsimp only [h]
    split_ifs with hx
    · subst hx
      rw [nonlocalEvolutionSol_centeredNormal_eq_cos_integral d hσ_pos hu.2.2.2.1 hu.2.1 t 0]
      simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h_int_nn : 0 ≤ ∫ ξ, realEvolvedSpectrum d σ u0hat t ξ :=
        integral_nonneg (realEvolvedSpectrum_nonneg d σ hu.1 t)
      rw [abs_of_nonneg h_int_nn]
      let diff : ℝ → ℝ := fun ξ ↦
        Real.exp ((d - 1) * t) * u0hat ξ - realEvolvedSpectrum d σ u0hat t ξ
      have hdiff_int : Integrable diff :=
        (hu.2.2.2.1.const_mul _).sub (integrable_realEvolvedSpectrum d hσ_pos hu.2.2.2.1 t)
      have hdiff_nn : ∀ ξ : ℝ, 0 ≤ diff ξ := fun ξ ↦ by
        dsimp only [diff, realEvolvedSpectrum_def]
        have hj : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff,
            show -2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2 = -(2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) by ring]
          exact neg_nonpos.mpr (by positivity)
        have hexp_le : Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) ≤
            Real.exp ((d - 1) * t) := by
          rw [Real.exp_le_exp]
          calc t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)
              ≤ t * (d * 1 - 1) := mul_le_mul_of_nonneg_left (by nlinarith) ht.le
            _ = (d - 1) * t := by ring
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hexp_le (hu.1 ξ))
      have hdiff_pos : 0 < ∫ ξ, diff ξ := by
        refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hdiff_nn)
          hdiff_int).mpr ?_
        have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support diff := fun ξ hξ ↦ by
          rw [Function.mem_support]
          dsimp only [diff, realEvolvedSpectrum_def]
          have hsq : 0 < 2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2 := by
            have := hξ.1; positivity
          have hj : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) < 1 :=
            Real.exp_lt_one_iff.mpr (by linarith)
          have hexp_lt : Real.exp (t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)) <
              Real.exp ((d - 1) * t) := by
            rw [Real.exp_lt_exp]
            calc t * (d * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) - 1)
                < t * (d * 1 - 1) := mul_lt_mul_of_pos_left (by nlinarith) ht
              _ = (d - 1) * t := by ring
          exact (sub_pos.mpr (mul_lt_mul_of_pos_right hexp_lt (hu.pos_of_pos hξ.1))).ne'
        have hm : 0 < volume (Ioo (0 : ℝ) 1) := by
          rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
          exact zero_lt_one
        exact lt_of_lt_of_le hm (measure_mono hsub)
      have hdiff_eq : ∫ ξ, diff ξ =
          (∫ ξ, u0hat ξ) * Real.exp ((d - 1) * t) - ∫ ξ, realEvolvedSpectrum d σ u0hat t ξ := by
        dsimp only [diff]
        rw [integral_sub (hu.2.2.2.1.const_mul _)
          (integrable_realEvolvedSpectrum d hσ_pos hu.2.2.2.1 t),
          integral_const_mul, mul_comm (Real.exp _)]
      linarith
    · have hx_pos : 0 < |x| := abs_pos.mpr hx
      have h7 := leibniz_two_sided_estimate hd hσ_pos ht hx_pos (hu.at hx_pos)
      rw [hev_re_norm x, hu_even x]
      have h_pos_re : 0 < (nonlocalEvolutionSol d (centeredNormal σ)
          (fun ξ ↦ (u0hat ξ : ℂ)) t |x|).re := by
        have hA_pos : 0 < blockA u0hat |x| 0 + 2 * blockA u0hat |x| 1 :=
          blockA_zero_add_two_mul_one_pos (hu.at hx_pos)
        have hexp_pos : 0 < Real.exp
            (t * (d * (kernelFourier (centeredNormal σ) (1 / (4 * |x|))).re - 1)) :=
          Real.exp_pos _
        linarith [mul_pos hA_pos hexp_pos, h7.1, h7.2.1]
      rw [abs_of_pos h_pos_re]
      exact h7.2.2.1.trans h7.2.2.2

end Papers.arxiv_2512_12700
