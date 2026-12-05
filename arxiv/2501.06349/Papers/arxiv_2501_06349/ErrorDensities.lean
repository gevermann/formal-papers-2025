module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Gagnon,
   "Simple proof of robustness for Bayesian heavy-tailed linear regression models",
   arXiv:2501.06349, https://arxiv.org/abs/2501.06349.
   Original paper copyright (c) 2025 Philippe Gagnon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Heavy-Tailed Error Densities and Outlier Asymptotics (arXiv:2501.06349)

Formalization of the error-density assumptions, canonical Student-$t$ and log-Pareto-tailed normal
(LPTN) families, single-outlier scaled-density limit, outlier sample-size condition, and dominating
tail bounds from Philippe Gagnon, *Simple proof of robustness for Bayesian heavy-tailed linear
regression models* (`arXiv:2501.06349`,
`Simple_proof_robustness_linear_regression.tex`).

## Main declarations

* `ProbabilityTheory.IsRegularlyVaryingTail`, `ProbabilityTheory.IsLogRegularlyVaryingTail`,
  `ProbabilityTheory.ErrorTailType`, `ProbabilityTheory.ErrorTailType.Satisfies`,
  `ProbabilityTheory.ErrorTailType.scaleFactor`, `ProbabilityTheory.IsHeavyTailedErrorPDF`:
  Assumption 1 (`\label{ass:PDF}`) and its measurability, integrability, monotonicity, and
  asymptotic two-sided tail-bound API.
* `ProbabilityTheory.isHeavyTailedErrorPDF_studentTPDFReal`: Proposition 1 (`\label{prop:Student}`),
  showing every Student-$t$ PDF (`TauCeti.Probability.studentTPDFReal ν`, `0 < ν`) satisfies
  Assumption 1 with regularly varying tails of index `ν`.
* `ProbabilityTheory.lptnThreshold`, `ProbabilityTheory.lptnLambda`,
  `ProbabilityTheory.lptnPDFReal`, `ProbabilityTheory.one_lt_lptnThreshold`,
  `ProbabilityTheory.cdf_lptnThreshold`, `ProbabilityTheory.gaussianReal_Icc_lptnThreshold`,
  `ProbabilityTheory.lptnLambda_pos`, `ProbabilityTheory.integral_lptnPDFReal_eq_one`,
  `ProbabilityTheory.isHeavyTailedErrorPDF_lptnPDFReal`: canonical LPTN density and Proposition 2
  (`\label{prop:LPTN}`).
* `ProbabilityTheory.tendsto_scaled_errorPDF_div_atTop`,
  `ProbabilityTheory.tendsto_scaled_errorPDF_div_atBot`,
  `ProbabilityTheory.tendsto_scaled_errorPDF_div_of_tendsto_abs`: Proposition 3
  (`\label{prop:limit_PDF}`), the limiting ratio `(σ⁻¹ * f ((y - x ⬝ᵥ β) / σ)) / (g σ * f y) → 1`.
* `ProbabilityTheory.ErrorTailType.SampleSizeCondition`,
  `ProbabilityTheory.ErrorTailType.sampleSizeCondition_regularlyVarying_iff_div_lt`,
  `ProbabilityTheory.ErrorTailType.sampleSizeCondition_logRegularlyVarying_iff_div_le`:
  Assumption 3 (`\label{ass:sample_size}`).
* `ProbabilityTheory.exists_dom_bound_lemma1`: Lemma 1 (`\label{lemma:1}`), uniform-in-`σ`
  dominating bound for large `ω`.
* `ProbabilityTheory.tendsto_inv_pow_mul_prod_inv_errorPDF`,
  `ProbabilityTheory.tendsto_prod_inv_errorPDF_mul_exp_neg`: Lemma 2 (`\label{lemma:2}`) and the
  exponential-tail dominance limit for sub-exponential coefficient priors.

## Source correspondence

* Section 2, Assumption 1 (`\label{ass:PDF}`): `IsRegularlyVaryingTail`,
  `IsLogRegularlyVaryingTail`, `ErrorTailType`, `IsHeavyTailedErrorPDF`,
  `isHeavyTailedErrorPDF_iff`.
* Section 2, Proposition 1 (`\label{prop:Student}`): `isHeavyTailedErrorPDF_studentTPDFReal`.
* Section 2, Proposition 2 (`\label{prop:LPTN}`): `lptnThreshold`, `lptnLambda`, `lptnPDFReal`,
  `one_lt_lptnThreshold`, `cdf_lptnThreshold`, `gaussianReal_Icc_lptnThreshold`, `lptnLambda_pos`,
  `integral_lptnPDFReal_eq_one`, `isHeavyTailedErrorPDF_lptnPDFReal`.
* Section 3, Proposition 3 (`\label{prop:limit_PDF}`): `tendsto_scaled_errorPDF_div_atTop`,
  `tendsto_scaled_errorPDF_div_atBot`, `tendsto_scaled_errorPDF_div_of_tendsto_abs`.
* Section 3, Assumption 3 (`\label{ass:sample_size}`): `ErrorTailType.SampleSizeCondition`,
  `ErrorTailType.sampleSizeCondition_regularlyVarying_iff_div_lt`,
  `ErrorTailType.sampleSizeCondition_logRegularlyVarying_iff_div_le`.
* Appendix B, Lemma 1 (`\label{lemma:1}`): `exists_dom_bound_lemma1`.
* Appendix B, Lemma 2 (`\label{lemma:2}`): `tendsto_inv_pow_mul_prod_inv_errorPDF`,
  `tendsto_prod_inv_errorPDF_mul_exp_neg`.

-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Matrix Topology

namespace Papers.arxiv_2501_06349

/-! ### 1. Heavy-Tailed Error Density Assumptions (`\label{ass:PDF}`) -/

/-- A function `f : ℝ → ℝ` has regularly varying tails with scale constant `Cf > 0` and tail index
`α > 0` when `f y / (Cf * |y| ^ (-(α + 1))) → 1` as `y → ±∞`. -/
def IsRegularlyVaryingTail (f : ℝ → ℝ) (Cf α : ℝ) : Prop :=
  0 < Cf ∧ 0 < α ∧
    Tendsto (fun y : ℝ ↦ f y / (Cf * |y| ^ (-(α + 1)))) atTop (𝓝 1) ∧
    Tendsto (fun y : ℝ ↦ f y / (Cf * |y| ^ (-(α + 1)))) atBot (𝓝 1)

/-- Characterization of `ProbabilityTheory.IsRegularlyVaryingTail`. -/
@[simp, grind =]
theorem isRegularlyVaryingTail_iff (f : ℝ → ℝ) (Cf α : ℝ) :
    IsRegularlyVaryingTail f Cf α ↔
      0 < Cf ∧ 0 < α ∧
        Tendsto (fun y : ℝ ↦ f y / (Cf * |y| ^ (-(α + 1)))) atTop (𝓝 1) ∧
        Tendsto (fun y : ℝ ↦ f y / (Cf * |y| ^ (-(α + 1)))) atBot (𝓝 1) :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` has log-regularly varying tails with scale constant `Cf > 0` and tail
index `α > 0` when `f y / (Cf * |y| ^ (-1) * (log |y|) ^ (-(α + 1))) → 1` as `y → ±∞`. -/
def IsLogRegularlyVaryingTail (f : ℝ → ℝ) (Cf α : ℝ) : Prop :=
  0 < Cf ∧ 0 < α ∧
    Tendsto (fun y : ℝ ↦ f y / (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))))
      atTop (𝓝 1) ∧
    Tendsto (fun y : ℝ ↦ f y / (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))))
      atBot (𝓝 1)

/-- Characterization of `ProbabilityTheory.IsLogRegularlyVaryingTail`. -/
@[simp, grind =]
theorem isLogRegularlyVaryingTail_iff (f : ℝ → ℝ) (Cf α : ℝ) :
    IsLogRegularlyVaryingTail f Cf α ↔
      0 < Cf ∧ 0 < α ∧
        Tendsto (fun y : ℝ ↦ f y / (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))))
          atTop (𝓝 1) ∧
        Tendsto (fun y : ℝ ↦ f y / (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))))
          atBot (𝓝 1) :=
  Iff.rfl

/-- Classification of heavy-tailed error density tails into regularly varying (Student-$t$-type)
and log-regularly varying (LPTN-type), parametrized by tail constant `Cf` and index `α`. -/
inductive ErrorTailType
  /-- Regularly varying tail `~ Cf * |y| ^ (-(α + 1))`. -/
  | regularlyVarying (Cf α : ℝ)
  /-- Log-regularly varying tail `~ Cf * |y| ^ (-1) * (log |y|) ^ (-(α + 1))`. -/
  | logRegularlyVarying (Cf α : ℝ)

/-- Tail-asymptotic condition corresponding to an `ErrorTailType`. -/
def ErrorTailType.Satisfies (t : ErrorTailType) (f : ℝ → ℝ) : Prop :=
  match t with
  | .regularlyVarying Cf α => IsRegularlyVaryingTail f Cf α
  | .logRegularlyVarying Cf α => IsLogRegularlyVaryingTail f Cf α

/-- Evaluation of `ErrorTailType.Satisfies` on `.regularlyVarying Cf α`. -/
@[simp, grind =]
theorem ErrorTailType.satisfies_regularlyVarying (Cf α : ℝ) (f : ℝ → ℝ) :
    (ErrorTailType.regularlyVarying Cf α).Satisfies f ↔ IsRegularlyVaryingTail f Cf α :=
  Iff.rfl

/-- Evaluation of `ErrorTailType.Satisfies` on `.logRegularlyVarying Cf α`. -/
@[simp, grind =]
theorem ErrorTailType.satisfies_logRegularlyVarying (Cf α : ℝ) (f : ℝ → ℝ) :
    (ErrorTailType.logRegularlyVarying Cf α).Satisfies f ↔ IsLogRegularlyVaryingTail f Cf α :=
  Iff.rfl

/-- Asymptotic scale factor `g(σ)` appearing in the outlier limit `(1/σ) f((y - xᵀβ)/σ) / f(y)`
for scale `σ > 0`: `σ ^ α` in the regularly varying case and `1` in the log-regularly varying
case. -/
noncomputable def ErrorTailType.scaleFactor (t : ErrorTailType) (σ : ℝ) : ℝ :=
  match t with
  | .regularlyVarying _ α => σ ^ α
  | .logRegularlyVarying _ _ => 1

/-- Evaluation of `ErrorTailType.scaleFactor` on `.regularlyVarying Cf α`. -/
@[simp, grind =]
theorem ErrorTailType.scaleFactor_regularlyVarying (Cf α σ : ℝ) :
    (ErrorTailType.scaleFactor (.regularlyVarying Cf α)) σ = σ ^ α :=
  rfl

/-- Evaluation of `ErrorTailType.scaleFactor` on `.logRegularlyVarying Cf α`. -/
@[simp, grind =]
theorem ErrorTailType.scaleFactor_logRegularlyVarying (Cf α σ : ℝ) :
    (ErrorTailType.scaleFactor (.logRegularlyVarying Cf α)) σ = 1 :=
  rfl

/-- For any positive scale `σ > 0`, the tail scale factor `t.scaleFactor σ` is positive. -/
theorem ErrorTailType.scaleFactor_pos (t : ErrorTailType) {σ : ℝ} (hσ : 0 < σ) :
    0 < t.scaleFactor σ := by
  cases t with
  | regularlyVarying _ α => exact Real.rpow_pos_of_pos hσ α
  | logRegularlyVarying _ _ => exact one_pos

/-- Regularity and heavy-tail hypotheses on an error probability density function `f : ℝ → ℝ`:
unit total integral, strict positivity, evenness, monotonicity in `|y|`, uniform boundedness, and
either regularly varying or log-regularly varying tails. -/
structure IsHeavyTailedErrorPDF (f : ℝ → ℝ) (t : ErrorTailType) : Prop where
  /-- Total Lebesgue integral equals `1`. -/
  integral_eq_one : ∫ y : ℝ, f y = 1
  /-- Strict positivity everywhere on `ℝ`. -/
  pos : ∀ y, 0 < f y
  /-- Symmetry about the origin: `f y = f |y|`. -/
  even : ∀ y, f y = f |y|
  /-- Monotone decay in magnitude: `|y₁| ≤ |y₂| → f |y₂| ≤ f |y₁|`. -/
  anti_abs : ∀ y₁ y₂, |y₁| ≤ |y₂| → f |y₂| ≤ f |y₁|
  /-- Uniform upper bound `f ≤ C` for some `C > 0`. -/
  bdd : ∃ C > 0, ∀ y, f y ≤ C
  /-- Regularly varying or log-regularly varying tail asymptotic. -/
  tail : t.Satisfies f

/-- Conjunction characterization of `ProbabilityTheory.IsHeavyTailedErrorPDF`. -/
theorem isHeavyTailedErrorPDF_iff (f : ℝ → ℝ) (t : ErrorTailType) :
    IsHeavyTailedErrorPDF f t ↔
      (∫ y : ℝ, f y = 1) ∧ (∀ y, 0 < f y) ∧ (∀ y, f y = f |y|) ∧
        (∀ y₁ y₂, |y₁| ≤ |y₂| → f |y₂| ≤ f |y₁|) ∧ (∃ C > 0, ∀ y, f y ≤ C) ∧ t.Satisfies f :=
  ⟨fun h ↦ ⟨h.integral_eq_one, h.pos, h.even, h.anti_abs, h.bdd, h.tail⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsHeavyTailedErrorPDF

/-- A heavy-tailed error PDF is antitone on `[0, ∞)`. -/
theorem antitoneOn_Ici {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t) :
    AntitoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  have h1 : |x| = x := abs_of_nonneg hx
  have h2 : |y| = y := abs_of_nonneg hy
  rw [← h1, ← h2]
  exact hf.anti_abs x y (by simpa [h1, h2] using hxy)

/-- A heavy-tailed error PDF is Borel measurable, deduced from evenness and antitonicity on
`[0, ∞)`. -/
theorem measurable {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t) :
    Measurable f := by
  have hanti : Antitone (fun x : ℝ ↦ f (max x 0)) := fun x y hxy ↦
    hf.antitoneOn_Ici (le_max_right x 0) (le_max_right y 0) (max_le_max hxy le_rfl)
  have heq : f = (fun x : ℝ ↦ f (max x 0)) ∘ abs := funext fun y ↦ by
    rw [Function.comp_apply, max_eq_left (abs_nonneg y), hf.even y]
  rw [heq]
  exact hanti.measurable.comp continuous_abs.measurable

/-- A heavy-tailed error PDF is Lebesgue integrable on `ℝ`, since its integral is `1 ≠ 0`. -/
theorem integrable {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t) :
    Integrable f := by
  by_contra hnot
  have hz : ∫ y : ℝ, f y = 0 := integral_undef hnot
  linarith [hf.integral_eq_one]

/-- A heavy-tailed error PDF is nonnegative everywhere. -/
theorem nonneg {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t) (y : ℝ) :
    0 ≤ f y :=
  (hf.pos y).le

/-- A heavy-tailed error PDF is invariant under negation: `f (-y) = f y`. -/
theorem neg {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t) (y : ℝ) :
    f (-y) = f y := by
  rw [hf.even (-y), abs_neg, ← hf.even y]

/-- A heavy-tailed error PDF attains its global maximum at `0`. -/
theorem le_zero {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t) (y : ℝ) :
    f y ≤ f 0 := by
  rw [hf.even y, ← abs_zero]
  exact hf.anti_abs 0 y (by simp)

/-- A heavy-tailed error PDF satisfies `f y₂ ≤ f y₁` whenever `|y₁| ≤ |y₂|`. -/
theorem anti_of_abs_le {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {y₁ y₂ : ℝ} (h : |y₁| ≤ |y₂|) : f y₂ ≤ f y₁ := by
  rw [hf.even y₁, hf.even y₂]
  exact hf.anti_abs y₁ y₂ h

/-- Two-sided asymptotic bounds in the regularly varying case: for every `δ > 0`, there exists
`y₀ > 0` such that `(1 - δ) * Cf * |y| ^ (-(α + 1)) < f y < (1 + δ) * Cf * |y| ^ (-(α + 1))`
whenever `y₀ ≤ |y|`. -/
theorem eventually_bounds_regVar {f : ℝ → ℝ} {Cf α : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.regularlyVarying Cf α)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y₀ > 0, ∀ y, y₀ ≤ |y| →
      (1 - δ) * (Cf * |y| ^ (-(α + 1))) < f y ∧ f y < (1 + δ) * (Cf * |y| ^ (-(α + 1))) := by
  obtain ⟨hCf, _, htop, hbot⟩ := hf.tail
  have hmem : Set.Ioo (1 - δ) (1 + δ) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨M₁, hM₁⟩ := (htop.eventually hmem).exists_forall_of_atTop
  obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (hbot.eventually hmem)
  refine ⟨max M₁ (max (-M₂) 1), by positivity, fun y hy ↦ ?_⟩
  have hden : 0 < Cf * |y| ^ (-(α + 1)) :=
    mul_pos hCf (Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) hy) _)
  have hratio : f y / (Cf * |y| ^ (-(α + 1))) ∈ Set.Ioo (1 - δ) (1 + δ) := by
    rcases le_total 0 y with hy0 | hy0
    · have hle : M₁ ≤ y := by linarith [le_max_left M₁ (max (-M₂) 1), abs_of_nonneg hy0]
      exact hM₁ y hle
    · have hM : -M₂ ≤ -y :=
        (le_trans (le_max_left (-M₂) 1) (le_max_right M₁ (max (-M₂) 1))).trans
          (by simpa [abs_of_nonpos hy0] using hy)
      exact hM₂ y (by linarith)
  exact ⟨(lt_div_iff₀ hden).mp hratio.1, (div_lt_iff₀ hden).mp hratio.2⟩

/-- Two-sided asymptotic bounds in the log-regularly varying case: for every `δ > 0`, there exists
`y₀ > 1` such that `(1 - δ) * (Cf * |y| ^ (-1) * (log |y|) ^ (-(α + 1))) < f y < ...` whenever
`y₀ ≤ |y|`. -/
theorem eventually_bounds_logRegVar {f : ℝ → ℝ} {Cf α : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.logRegularlyVarying Cf α)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y₀ > 1, ∀ y, y₀ ≤ |y| →
      (1 - δ) * (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))) < f y ∧
        f y < (1 + δ) * (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))) := by
  obtain ⟨hCf, _, htop, hbot⟩ := hf.tail
  have hmem : Set.Ioo (1 - δ) (1 + δ) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨M₁, hM₁⟩ := (htop.eventually hmem).exists_forall_of_atTop
  obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (hbot.eventually hmem)
  refine ⟨max M₁ (max (-M₂) 2), lt_of_lt_of_le (by norm_num)
    (le_trans (le_max_right _ _) (le_max_right _ _)), fun y hy ↦ ?_⟩
  have hy1 : 1 < |y| := lt_of_lt_of_le
    (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))) hy
  have hden : 0 < Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1)) :=
    mul_pos (mul_pos hCf (Real.rpow_pos_of_pos (lt_trans one_pos hy1) _))
      (Real.rpow_pos_of_pos (Real.log_pos hy1) _)
  have hratio : f y / (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))) ∈
      Set.Ioo (1 - δ) (1 + δ) := by
    rcases le_total 0 y with hy0 | hy0
    · have hle : M₁ ≤ y := by linarith [le_max_left M₁ (max (-M₂) 2), abs_of_nonneg hy0]
      exact hM₁ y hle
    · have hM : -M₂ ≤ -y :=
        (le_trans (le_max_left (-M₂) 2) (le_max_right M₁ (max (-M₂) 2))).trans
          (by simpa [abs_of_nonpos hy0] using hy)
      exact hM₂ y (by linarith)
  exact ⟨(lt_div_iff₀ hden).mp hratio.1, (div_lt_iff₀ hden).mp hratio.2⟩

end IsHeavyTailedErrorPDF

/-! ### 2. Student's t Distribution (`\label{prop:Student}`) -/

/-- For every positive degree-of-freedom parameter `ν > 0`, the Student-$t$ density
`TauCeti.Probability.studentTPDFReal ν` is a heavy-tailed error PDF with regularly varying tails of
index `ν` and constant `Γ((ν + 1) / 2) * ν ^ (ν / 2) / (√π * Γ(ν / 2))`. -/
theorem isHeavyTailedErrorPDF_studentTPDFReal {ν : ℝ} (hν : 0 < ν) :
    IsHeavyTailedErrorPDF (TauCeti.Probability.studentTPDFReal ν)
      (.regularlyVarying
        (Real.Gamma ((ν + 1) / 2) * ν ^ (ν / 2) / (Real.sqrt Real.pi * Real.Gamma (ν / 2))) ν) := by
  set Cf : ℝ :=
    Real.Gamma ((ν + 1) / 2) * ν ^ (ν / 2) / (Real.sqrt Real.pi * Real.Gamma (ν / 2))
  have hCf_pos : 0 < Cf :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hν _))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))
  have hanti : ∀ y₁ y₂ : ℝ, |y₁| ≤ |y₂| →
      TauCeti.Probability.studentTPDFReal ν |y₂| ≤
        TauCeti.Probability.studentTPDFReal ν |y₁| := fun y₁ y₂ hy ↦ by
    rw [TauCeti.Probability.studentTPDFReal_of_pos hν,
      TauCeti.Probability.studentTPDFReal_of_pos hν]
    refine mul_le_mul_of_nonneg_left ?_ (TauCeti.Probability.studentT_const_pos hν).le
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    gcongr
  have hlim_top : Tendsto
      (fun y : ℝ ↦ TauCeti.Probability.studentTPDFReal ν y / (Cf * |y| ^ (-(ν + 1))))
      atTop (𝓝 1) := by
    have hbase : Tendsto (fun y : ℝ ↦ (1 + ν / y ^ 2) ^ (-((ν + 1) / 2))) atTop (𝓝 1) := by
      have harg : Tendsto (fun y : ℝ ↦ 1 + ν / y ^ 2) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
      rw [add_zero] at harg
      have hc := (Real.continuousAt_rpow_const 1 (-((ν + 1) / 2)) (Or.inl one_ne_zero)).tendsto.comp
        harg
      rwa [Real.one_rpow] at hc
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hya : 0 < |y| := abs_pos.mpr hy.ne'
    have hfac : 1 + y ^ 2 / ν = (|y| ^ 2 / ν) * (1 + ν / y ^ 2) := by
      rw [sq_abs]
      field_simp [hν.ne', hy.ne']
      ring
    have hrpow1 : (|y| ^ 2 / ν) ^ (-((ν + 1) / 2)) =
        |y| ^ (-(ν + 1)) * ν ^ ((ν + 1) / 2) := by
      rw [Real.div_rpow (sq_nonneg _) hν.le, ← Real.rpow_natCast |y| 2,
        ← Real.rpow_mul (abs_nonneg y), div_eq_mul_inv, ← Real.rpow_neg hν.le]
      congr 2
      · norm_num
        ring
      · ring
    have hnu : ν ^ ((ν + 1) / 2) = Real.sqrt ν * ν ^ (ν / 2) := by
      rw [show (ν + 1) / 2 = 1 / 2 + ν / 2 by ring, Real.rpow_add hν, ← Real.sqrt_eq_rpow ν]
    rw [TauCeti.Probability.studentTPDFReal_of_pos hν, hfac,
      Real.mul_rpow (by positivity) (by positivity), hrpow1, hnu, Real.sqrt_mul hν.le]
    have hG1 : Real.Gamma ((ν + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsqnu : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hnur : ν ^ (ν / 2) ≠ 0 := (Real.rpow_pos_of_pos hν _).ne'
    have hyr : |y| ^ (-(ν + 1)) ≠ 0 := (Real.rpow_pos_of_pos hya _).ne'
    simp only [Cf]
    field_simp
  have hlim_bot : Tendsto
      (fun y : ℝ ↦ TauCeti.Probability.studentTPDFReal ν y / (Cf * |y| ^ (-(ν + 1))))
      atBot (𝓝 1) := by
    refine (hlim_top.comp tendsto_neg_atBot_atTop).congr fun y ↦ ?_
    simp [TauCeti.Probability.studentTPDFReal_neg]
  refine
    { integral_eq_one := TauCeti.Probability.integral_studentTPDFReal hν
      pos := TauCeti.Probability.studentTPDFReal_pos hν
      even := fun y ↦ by simp [TauCeti.Probability.studentTPDFReal_of_pos hν, sq_abs]
      anti_abs := hanti
      bdd := ⟨TauCeti.Probability.studentTPDFReal ν 0,
        TauCeti.Probability.studentTPDFReal_pos hν 0, fun y ↦ by
        simpa [TauCeti.Probability.studentTPDFReal_of_pos hν, sq_abs] using
          hanti 0 y (by simp)⟩
      tail := ⟨hCf_pos, hν, hlim_top, hlim_bot⟩ }

/-! ### 3. Log-Pareto-Tailed Normal (LPTN) Density (`\label{prop:LPTN}`) -/

/-- Threshold parameter `ϑ(ρ) = Φ⁻¹((1 + ρ) / 2)` of the log-Pareto-tailed normal (LPTN)
density with hyperparameter `ρ`. -/
noncomputable def lptnThreshold (ρ : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile ((1 + ρ) / 2)

/-- Definitional unfolding of `ProbabilityTheory.lptnThreshold`. -/
theorem lptnThreshold_def (ρ : ℝ) :
    lptnThreshold ρ = (gaussianReal 0 1).quantile ((1 + ρ) / 2) :=
  rfl

/-- Tail exponent `λ(ρ) = 2 (1 - ρ)⁻¹ φ(ϑ) ϑ log(ϑ)` of the log-Pareto-tailed normal (LPTN)
density with hyperparameter `ρ`. -/
noncomputable def lptnLambda (ρ : ℝ) : ℝ :=
  2 * (1 - ρ)⁻¹ * gaussianPDFReal 0 1 (lptnThreshold ρ) * lptnThreshold ρ *
    Real.log (lptnThreshold ρ)

/-- Definitional unfolding of `ProbabilityTheory.lptnLambda`. -/
theorem lptnLambda_def (ρ : ℝ) :
    lptnLambda ρ = 2 * (1 - ρ)⁻¹ * gaussianPDFReal 0 1 (lptnThreshold ρ) * lptnThreshold ρ *
      Real.log (lptnThreshold ρ) :=
  rfl

/-- Log-Pareto-tailed normal (LPTN) probability density function with hyperparameter `ρ`:
standard normal on `[-ϑ, ϑ]` and log-Pareto tails outside `[-ϑ, ϑ]`. -/
noncomputable def lptnPDFReal (ρ y : ℝ) : ℝ :=
  if |y| ≤ lptnThreshold ρ then gaussianPDFReal 0 1 y
  else gaussianPDFReal 0 1 (lptnThreshold ρ) * (lptnThreshold ρ / |y|) *
    (Real.log (lptnThreshold ρ) / Real.log |y|) ^ (lptnLambda ρ + 1)

/-- Definitional unfolding of `ProbabilityTheory.lptnPDFReal`. -/
theorem lptnPDFReal_def (ρ y : ℝ) :
    lptnPDFReal ρ y =
      if |y| ≤ lptnThreshold ρ then gaussianPDFReal 0 1 y
      else gaussianPDFReal 0 1 (lptnThreshold ρ) * (lptnThreshold ρ / |y|) *
        (Real.log (lptnThreshold ρ) / Real.log |y|) ^ (lptnLambda ρ + 1) :=
  rfl

/-- In the central region `|y| ≤ lptnThreshold ρ`, `lptnPDFReal ρ` coincides with the standard
normal density. -/
@[simp]
theorem lptnPDFReal_of_abs_le {ρ y : ℝ} (hy : |y| ≤ lptnThreshold ρ) :
    lptnPDFReal ρ y = gaussianPDFReal 0 1 y :=
  ite_eq_left hy

/-- Outside the central region (`lptnThreshold ρ < |y|`), `lptnPDFReal ρ` evaluates to the
log-Pareto tail formula. -/
@[simp]
theorem lptnPDFReal_of_lt_abs {ρ y : ℝ} (hy : lptnThreshold ρ < |y|) :
    lptnPDFReal ρ y = gaussianPDFReal 0 1 (lptnThreshold ρ) * (lptnThreshold ρ / |y|) *
      (Real.log (lptnThreshold ρ) / Real.log |y|) ^ (lptnLambda ρ + 1) :=
  ite_eq_right (not_le.mpr hy)

/-- Symmetry of `ProbabilityTheory.lptnPDFReal` under negation. -/
@[simp]
theorem lptnPDFReal_neg (ρ y : ℝ) : lptnPDFReal ρ (-y) = lptnPDFReal ρ y := by
  by_cases hy : |y| ≤ lptnThreshold ρ
  · have hy' : |-y| ≤ lptnThreshold ρ := by simpa [abs_neg] using hy
    rw [lptnPDFReal_of_abs_le hy', lptnPDFReal_of_abs_le hy,
      TauCeti.Probability.gaussianPDFReal_zero_neg]
  · have hy' : lptnThreshold ρ < |-y| := by simpa [abs_neg] using not_le.mp hy
    rw [lptnPDFReal_of_lt_abs hy', lptnPDFReal_of_lt_abs (not_le.mp hy), abs_neg]

private lemma lptn_half_lt_cdf_one : (1 : ℝ) / 2 < cdf (gaussianReal 0 1) 1 := by
  rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one

/-- For `ρ ∈ (2Φ(1) - 1, 1)`, the standard normal CDF at the LPTN threshold `ϑ(ρ)` equals
`(1 + ρ) / 2`. -/
theorem cdf_lptnThreshold {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (2 * cdf (gaussianReal 0 1) 1 - 1) 1) :
    cdf (gaussianReal 0 1) (lptnThreshold ρ) = (1 + ρ) / 2 := by
  have h0ρ : 0 < ρ := by linarith [hρ.1, lptn_half_lt_cdf_one]
  have hu : (1 + ρ) / 2 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith [hρ.2]⟩
  have hρIoo : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ.2⟩
  rw [lptnThreshold_def, TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hcancel : Real.sqrt 2 * Real.erfInv (2 * ((1 + ρ) / 2) - 1) / Real.sqrt 2 =
      Real.erfInv ρ := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [show 2 * ((1 + ρ) / 2) - 1 = ρ by ring]
    field_simp [hs2]
  rw [hcancel, Real.erf_erfInv hρIoo]

/-- For `ρ ∈ (2Φ(1) - 1, 1)`, the LPTN threshold satisfies `1 < ϑ(ρ)`. -/
theorem one_lt_lptnThreshold {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (2 * cdf (gaussianReal 0 1) 1 - 1) 1) :
    1 < lptnThreshold ρ := by
  rw [← (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt,
    cdf_lptnThreshold hρ]
  linarith [hρ.1]

/-- For `ρ ∈ (2Φ(1) - 1, 1)`, the standard normal probability of `[-ϑ(ρ), ϑ(ρ)]` is `ρ`. -/
theorem gaussianReal_Icc_lptnThreshold {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (2 * cdf (gaussianReal 0 1) 1 - 1) 1) :
    (gaussianReal 0 1).real (Set.Icc (-lptnThreshold ρ) (lptnThreshold ρ)) = ρ := by
  have hϑ : 1 < lptnThreshold ρ := one_lt_lptnThreshold hρ
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
    Ioo_subset_Icc_self Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, cdf_lptnThreshold hρ]
  ring

/-- For `ρ ∈ (2Φ(1) - 1, 1)`, the LPTN tail exponent `lptnLambda ρ` is strictly positive. -/
theorem lptnLambda_pos {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (2 * cdf (gaussianReal 0 1) 1 - 1) 1) :
    0 < lptnLambda ρ := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hϑ : 1 < lptnThreshold ρ := one_lt_lptnThreshold hρ
  have hpdf : 0 < gaussianPDFReal 0 1 (lptnThreshold ρ) :=
    gaussianPDFReal_pos 0 1 (lptnThreshold ρ) one_ne_zero
  have hlog : 0 < Real.log (lptnThreshold ρ) := Real.log_pos hϑ
  rw [lptnLambda_def]
  positivity

private lemma lptn_tail_integrable_and_integral {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (2 * cdf (gaussianReal 0 1) 1 - 1) 1) :
    IntegrableOn (lptnPDFReal ρ) (Set.Ioi (lptnThreshold ρ)) ∧
      ∫ y in Set.Ioi (lptnThreshold ρ), lptnPDFReal ρ y = (1 - ρ) / 2 := by
  set ϑ := lptnThreshold ρ
  set lam := lptnLambda ρ
  have hϑ : 1 < ϑ := one_lt_lptnThreshold hρ
  have hlam : 0 < lam := lptnLambda_pos hρ
  have hlogϑ : 0 < Real.log ϑ := Real.log_pos hϑ
  set K : ℝ := gaussianPDFReal 0 1 ϑ * ϑ * (Real.log ϑ) ^ (lam + 1)
  set G : ℝ → ℝ := fun y ↦ -(lam⁻¹) * (Real.log y) ^ (-lam)
  have hderiv : ∀ y ∈ Set.Ici ϑ,
      HasDerivAt G (y⁻¹ * (Real.log y) ^ (-(lam + 1))) y := fun y hy ↦ by
    have hy1 : 1 < y := lt_of_lt_of_le hϑ hy
    have hlog_pos : 0 < Real.log y := Real.log_pos hy1
    have h1 := Real.hasDerivAt_log (lt_trans one_pos hy1).ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (-lam)) ((-lam) * (Real.log y) ^ (-lam - 1))
        (Real.log y) := Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')
    have h3 := (h2.comp y h1).const_mul (-(lam⁻¹))
    have hexp : -lam - 1 = -(lam + 1) := by ring
    have hval : -(lam⁻¹) * ((-lam * (Real.log y) ^ (-lam - 1)) * y⁻¹) =
        y⁻¹ * (Real.log y) ^ (-(lam + 1)) := by
      rw [hexp]; field_simp [hlam.ne']
    exact hval ▸ h3
  have hnonneg : ∀ y ∈ Set.Ioi ϑ, 0 ≤ y⁻¹ * (Real.log y) ^ (-(lam + 1)) := fun y hy ↦ by
    have hy1 : 1 < y := lt_trans hϑ hy
    have hy0 : 0 < y := lt_trans one_pos hy1
    have hlog_pos : 0 < Real.log y := Real.log_pos hy1
    positivity
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop hlam).comp Real.tendsto_log_atTop).const_mul (-(lam⁻¹))
    simpa [G, Function.comp_def] using ht
  have hint_tail := integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hGlim
  have hval_tail := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hGlim
  have heq_Ioi : Set.EqOn (lptnPDFReal ρ) (fun y ↦ K * (y⁻¹ * (Real.log y) ^ (-(lam + 1))))
      (Set.Ioi ϑ) := fun y hy ↦ by
    have hy1 : 1 < y := lt_trans hϑ hy
    have hy0 : 0 < y := lt_trans one_pos hy1
    have hlog_pos : 0 < Real.log y := Real.log_pos hy1
    rw [lptnPDFReal_of_lt_abs (by rwa [abs_of_pos hy0]), abs_of_pos hy0,
      Real.div_rpow hlogϑ.le hlog_pos.le, div_eq_mul_inv (Real.log ϑ ^ _),
      ← Real.rpow_neg hlog_pos.le]
    simp only [K, ϑ, lam]
    ring
  refine ⟨IntegrableOn.congr_fun (hint_tail.const_mul K) heq_Ioi.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq_Ioi, integral_const_mul, hval_tail, zero_sub]
  have hlog_prod : (Real.log ϑ) ^ (lam + 1) * (Real.log ϑ) ^ (-lam) = Real.log ϑ := by
    rw [← Real.rpow_add hlogϑ]; simp
  have h1mρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ.2).ne'
  have hpdf : gaussianPDFReal 0 1 ϑ ≠ 0 := (gaussianPDFReal_pos 0 1 ϑ one_ne_zero).ne'
  have hϑ0 : ϑ ≠ 0 := (lt_trans one_pos hϑ).ne'
  calc K * -(-(lam⁻¹) * (Real.log ϑ) ^ (-lam))
      = gaussianPDFReal 0 1 ϑ * ϑ * ((Real.log ϑ) ^ (lam + 1) * (Real.log ϑ) ^ (-lam)) *
          lam⁻¹ := by simp only [K]; ring
    _ = gaussianPDFReal 0 1 ϑ * ϑ * Real.log ϑ * lam⁻¹ := by rw [hlog_prod]
    _ = (1 - ρ) / 2 := by
        simp only [lam, lptnLambda_def]
        change gaussianPDFReal 0 1 ϑ * ϑ * Real.log ϑ *
          (2 * (1 - ρ)⁻¹ * gaussianPDFReal 0 1 ϑ * ϑ * Real.log ϑ)⁻¹ = (1 - ρ) / 2
        field_simp [h1mρ, hpdf, hϑ0, hlogϑ.ne']

/-- For `ρ ∈ (2Φ(1) - 1, 1)`, the LPTN density integrates to `1` over `ℝ`. -/
theorem integral_lptnPDFReal_eq_one {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (2 * cdf (gaussianReal 0 1) 1 - 1) 1) :
    ∫ y : ℝ, lptnPDFReal ρ y = 1 := by
  set ϑ := lptnThreshold ρ
  have hϑ : 1 < ϑ := one_lt_lptnThreshold hρ
  obtain ⟨hint_pos, hval_pos⟩ := lptn_tail_integrable_and_integral hρ
  have hneg_ind : (fun y : ℝ ↦ (Set.Ioi ϑ).indicator (lptnPDFReal ρ) (-y)) =
      (Set.Iio (-ϑ)).indicator (lptnPDFReal ρ) := funext fun y ↦ by
    by_cases hy : y ∈ Set.Iio (-ϑ)
    · have hy' : -y ∈ Set.Ioi ϑ := by simp only [Set.mem_Ioi, Set.mem_Iio] at hy ⊢; linarith
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy, lptnPDFReal_neg]
    · have hy' : -y ∉ Set.Ioi ϑ := by simp only [Set.mem_Ioi, Set.mem_Iio] at hy ⊢; linarith
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  have hint_neg : IntegrableOn (lptnPDFReal ρ) (Set.Iio (-ϑ)) := by
    rw [← integrable_indicator_iff measurableSet_Iio, ← hneg_ind]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hint_pos).comp_neg
  have hval_neg : ∫ y in Set.Iio (-ϑ), lptnPDFReal ρ y = (1 - ρ) / 2 := by
    rw [← integral_indicator measurableSet_Iio, ← hneg_ind, integral_neg_eq_self,
      integral_indicator measurableSet_Ioi, hval_pos]
  have heq_Icc : Set.EqOn (lptnPDFReal ρ) (gaussianPDFReal 0 1) (Set.Icc (-ϑ) ϑ) := fun _ hy ↦
    lptnPDFReal_of_abs_le (abs_le.mpr hy)
  have hint_mid : IntegrableOn (lptnPDFReal ρ) (Set.Icc (-ϑ) ϑ) :=
    (integrable_gaussianPDFReal 0 1).integrableOn.congr_fun heq_Icc.symm measurableSet_Icc
  have hval_mid : ∫ y in Set.Icc (-ϑ) ϑ, lptnPDFReal ρ y = ρ := by
    rw [setIntegral_congr_fun measurableSet_Icc heq_Icc]
    have hreal : (gaussianReal 0 1).real (Set.Icc (-ϑ) ϑ) =
        ∫ y in Set.Icc (-ϑ) ϑ, gaussianPDFReal 0 1 y := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _)]
    rw [← hreal, gaussianReal_Icc_lptnThreshold hρ]
  have hIic_eq : Set.Iio (-ϑ) ∪ Set.Icc (-ϑ) ϑ = Set.Iic ϑ := by
    ext y
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
    · intro h
      rcases lt_or_ge y (-ϑ) with hy | hy
      · exact Or.inl hy
      · exact Or.inr ⟨hy, h⟩
  have hIic_disj : Disjoint (Set.Iio (-ϑ)) (Set.Icc (-ϑ) ϑ) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hx hy.1
  have hint_Iic : IntegrableOn (lptnPDFReal ρ) (Set.Iic ϑ) := hIic_eq ▸ hint_neg.union hint_mid
  have hval_Iic : ∫ y in Set.Iic ϑ, lptnPDFReal ρ y = (1 - ρ) / 2 + ρ := by
    rw [← hIic_eq, setIntegral_union hIic_disj measurableSet_Icc hint_neg hint_mid, hval_neg,
      hval_mid]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := ϑ),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint_pos,
    hval_Iic, hval_pos]
  ring

/-- For every hyperparameter `ρ ∈ (2Φ(1) - 1, 1)`, the LPTN density `lptnPDFReal ρ` is a
heavy-tailed error PDF with log-regularly varying tails of index `lptnLambda ρ` and constant
`φ(ϑ) * ϑ * (log ϑ) ^ (lptnLambda ρ + 1)`. -/
theorem isHeavyTailedErrorPDF_lptnPDFReal {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (2 * cdf (gaussianReal 0 1) 1 - 1) 1) :
    IsHeavyTailedErrorPDF (lptnPDFReal ρ)
      (.logRegularlyVarying
        (gaussianPDFReal 0 1 (lptnThreshold ρ) * lptnThreshold ρ *
          (Real.log (lptnThreshold ρ)) ^ (lptnLambda ρ + 1))
        (lptnLambda ρ)) := by
  set ϑ := lptnThreshold ρ
  set lam := lptnLambda ρ
  set Cf : ℝ := gaussianPDFReal 0 1 ϑ * ϑ * (Real.log ϑ) ^ (lam + 1)
  have hϑ : 1 < ϑ := one_lt_lptnThreshold hρ
  have hϑ0 : 0 < ϑ := lt_trans one_pos hϑ
  have hlogϑ : 0 < Real.log ϑ := Real.log_pos hϑ
  have hlam : 0 < lam := lptnLambda_pos hρ
  have hφ : 0 < gaussianPDFReal 0 1 ϑ := gaussianPDFReal_pos 0 1 ϑ one_ne_zero
  have hCf : 0 < Cf := by simp only [Cf]; positivity
  have hpos : ∀ y, 0 < lptnPDFReal ρ y := fun y ↦ by
    by_cases hy : |y| ≤ ϑ
    · rw [lptnPDFReal_of_abs_le hy]; exact gaussianPDFReal_pos 0 1 y one_ne_zero
    · have hy' : ϑ < |y| := not_le.mp hy
      rw [lptnPDFReal_of_lt_abs hy']
      exact mul_pos (mul_pos hφ (div_pos hϑ0 (lt_trans hϑ0 hy')))
        (Real.rpow_pos_of_pos (div_pos hlogϑ (Real.log_pos (lt_trans hϑ hy'))) _)
  have heven : ∀ y, lptnPDFReal ρ y = lptnPDFReal ρ |y| := fun y ↦ by
    by_cases hy : |y| ≤ ϑ
    · rw [lptnPDFReal_of_abs_le hy, lptnPDFReal_of_abs_le (by simpa [abs_abs] using hy)]
      rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, TauCeti.Probability.gaussianPDFReal_zero_neg]
    · have hy' : ϑ < |y| := not_le.mp hy
      rw [lptnPDFReal_of_lt_abs hy', lptnPDFReal_of_lt_abs (by simpa [abs_abs] using hy'),
        abs_abs]
  have hanti : ∀ y₁ y₂, |y₁| ≤ |y₂| → lptnPDFReal ρ |y₂| ≤ lptnPDFReal ρ |y₁| := by
    intro y₁ y₂ hy
    have ha₁ : 0 ≤ |y₁| := abs_nonneg y₁
    have ha₂ : 0 ≤ |y₂| := abs_nonneg y₂
    by_cases h1 : |y₁| ≤ ϑ
    · by_cases h2 : |y₂| ≤ ϑ
      · rw [lptnPDFReal_of_abs_le (by simpa [abs_abs] using h2),
          lptnPDFReal_of_abs_le (by simpa [abs_abs] using h1)]
        exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 ha₁ ha₂ hy
      · have h2' : ϑ < |y₂| := not_le.mp h2
        have hlog2 : 0 < Real.log |y₂| := Real.log_pos (lt_trans hϑ h2')
        have hrat1 : ϑ / |y₂| ≤ 1 := (div_le_one (lt_trans hϑ0 h2')).mpr h2'.le
        have hrat2 : (Real.log ϑ / Real.log |y₂|) ^ (lam + 1) ≤ 1 :=
          Real.rpow_le_one (div_nonneg hlogϑ.le hlog2.le)
            ((div_le_one hlog2).mpr (Real.log_le_log hϑ0 h2'.le)) (by linarith)
        rw [lptnPDFReal_of_lt_abs (by simpa [abs_abs] using h2'),
          lptnPDFReal_of_abs_le (by simpa [abs_abs] using h1), abs_abs]
        calc gaussianPDFReal 0 1 ϑ * (ϑ / |y₂|) * (Real.log ϑ / Real.log |y₂|) ^ (lam + 1)
            ≤ gaussianPDFReal 0 1 ϑ * 1 * 1 := mul_le_mul
              (mul_le_mul_of_nonneg_left hrat1 hφ.le) hrat2
              (Real.rpow_nonneg (div_nonneg hlogϑ.le hlog2.le) _) (mul_nonneg hφ.le zero_le_one)
          _ ≤ gaussianPDFReal 0 1 |y₁| := by
              simpa using TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 ha₁ hϑ0.le h1
    · have h1' : ϑ < |y₁| := not_le.mp h1
      have h2' : ϑ < |y₂| := lt_of_lt_of_le h1' hy
      have hlog1 : 0 < Real.log |y₁| := Real.log_pos (lt_trans hϑ h1')
      have hlog2 : 0 < Real.log |y₂| := Real.log_pos (lt_trans hϑ h2')
      have hy₁_pos : 0 < |y₁| := lt_trans hϑ0 h1'
      rw [lptnPDFReal_of_lt_abs (by simpa [abs_abs] using h2'),
        lptnPDFReal_of_lt_abs (by simpa [abs_abs] using h1'), abs_abs, abs_abs]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hϑ0.le hy₁_pos hy) hφ.le)
        (Real.rpow_le_rpow (div_nonneg hlogϑ.le hlog2.le)
          (div_le_div_of_nonneg_left hlogϑ.le hlog1 (Real.log_le_log hy₁_pos hy)) (by linarith))
        (Real.rpow_nonneg (div_nonneg hlogϑ.le hlog2.le) _) (mul_nonneg hφ.le (by positivity))
  have hlim_top : Tendsto
      (fun y : ℝ ↦ lptnPDFReal ρ y / (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(lam + 1))))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ϑ] with y hy
    have hy0 : 0 < y := lt_trans hϑ0 hy
    have hya : ϑ < |y| := by rwa [abs_of_pos hy0]
    have hlog_y : 0 < Real.log |y| := Real.log_pos (lt_trans hϑ hya)
    have heq : lptnPDFReal ρ y = Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(lam + 1)) := by
      rw [lptnPDFReal_of_lt_abs hya, Real.div_rpow hlogϑ.le hlog_y.le,
        div_eq_mul_inv (Real.log ϑ ^ _), ← Real.rpow_neg hlog_y.le, Real.rpow_neg_one]
      simp only [Cf, ϑ, lam]; ring
    rw [heq, div_self (mul_pos (mul_pos hCf (Real.rpow_pos_of_pos (abs_pos.mpr hy0.ne') _))
      (Real.rpow_pos_of_pos hlog_y _)).ne']
  refine
    { integral_eq_one := integral_lptnPDFReal_eq_one hρ
      pos := hpos
      even := heven
      anti_abs := hanti
      bdd := ⟨lptnPDFReal ρ 0, hpos 0, fun y ↦ by
        rw [heven y, ← abs_zero]; exact hanti 0 y (by simp)⟩
      tail := ⟨hCf, hlam, hlim_top, (hlim_top.comp tendsto_neg_atBot_atTop).congr fun y ↦ by
        simp [lptnPDFReal_neg]⟩ }

/-! ### 4. Scaled-Density Limit (`\label{prop:limit_PDF}`) -/

private lemma tendsto_scaled_regVar_div_shift_atTop {f : ℝ → ℝ} {Cf α : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.regularlyVarying Cf α)) (c : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ ↦ (σ⁻¹ * f ((y - c) / σ)) / (σ ^ α * f y)) atTop (𝓝 1) := by
  obtain ⟨hCf, _, htop, _⟩ := hf.tail
  have hu : Tendsto (fun y : ℝ ↦ (y - c) / σ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-c) tendsto_id).atTop_div_const hσ
  have hc_ratio : Tendsto (fun y : ℝ ↦ 1 - c / y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds (x := c).div_atTop
      tendsto_id)
  let q : ℝ → ℝ := fun u ↦ f u / (Cf * |u| ^ (-(α + 1)))
  have hq_y : Tendsto (fun y : ℝ ↦ (q y)⁻¹) atTop (𝓝 1) := by
    have h := htop.inv₀ one_ne_zero; rwa [inv_one] at h
  have hpow : Tendsto (fun y : ℝ ↦ (1 - c / y) ^ (-(α + 1))) atTop (𝓝 1) := by
    have h := (Real.continuousAt_rpow_const 1 (-(α + 1)) (Or.inl one_ne_zero)).tendsto.comp
      hc_ratio
    rwa [Real.one_rpow] at h
  have hprod : Tendsto (fun y : ℝ ↦ q ((y - c) / σ) * (q y)⁻¹ * (1 - c / y) ^ (-(α + 1)))
      atTop (𝓝 (1 * 1 * 1)) := ((htop.comp hu).mul hq_y).mul hpow
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max c 0)] with y hy
  have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy
  have hyc : 0 < y - c := sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hy)
  have hrpow_sub : ((y - c) / σ) ^ (-(α + 1)) = (y - c) ^ (-(α + 1)) * σ ^ (α + 1) := by
    rw [Real.div_rpow hyc.le hσ.le, div_eq_mul_inv, ← Real.rpow_neg hσ.le, neg_neg]
  have hsig_eq : σ⁻¹ * σ ^ (α + 1) = σ ^ α := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hσ, show (-1 : ℝ) + (α + 1) = α by ring]
  have hyc_div : (y - c) ^ (-(α + 1)) / y ^ (-(α + 1)) = (1 - c / y) ^ (-(α + 1)) := by
    rw [← Real.div_rpow hyc.le hy0.le]; congr 1; field_simp [hy0.ne']
  simp only [q, abs_of_pos hy0, abs_of_pos (div_pos hyc hσ), hrpow_sub, inv_div]
  rw [← hyc_div, ← hsig_eq]
  field_simp [(hf.pos y).ne', hCf.ne', hσ.ne', (Real.rpow_pos_of_pos hσ _).ne',
    (Real.rpow_pos_of_pos hy0 _).ne', (Real.rpow_pos_of_pos hyc _).ne']

private lemma tendsto_scaled_logRegVar_div_shift_atTop {f : ℝ → ℝ} {Cf α : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.logRegularlyVarying Cf α)) (c : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ ↦ (σ⁻¹ * f ((y - c) / σ)) / (1 * f y)) atTop (𝓝 1) := by
  obtain ⟨hCf, _, htop, _⟩ := hf.tail
  have hu : Tendsto (fun y : ℝ ↦ (y - c) / σ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-c) tendsto_id).atTop_div_const hσ
  have hc_ratio : Tendsto (fun y : ℝ ↦ 1 - c / y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds (x := c).div_atTop
      tendsto_id)
  let q : ℝ → ℝ := fun u ↦ f u / (Cf * |u| ^ (-1 : ℝ) * (Real.log |u|) ^ (-(α + 1)))
  have hq_y : Tendsto (fun y : ℝ ↦ (q y)⁻¹) atTop (𝓝 1) := by
    have h := htop.inv₀ one_ne_zero; rwa [inv_one] at h
  have hlin : Tendsto (fun y : ℝ ↦ (1 - c / y)⁻¹) atTop (𝓝 1) := by
    simpa using hc_ratio.inv₀ one_ne_zero
  have hlog_ratio : Tendsto (fun y : ℝ ↦ Real.log ((y - c) / σ) / Real.log y) atTop (𝓝 1) := by
    have hlog_c : Tendsto (fun y : ℝ ↦ Real.log (1 - c / y)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hc_ratio
      rwa [Real.log_one] at h
    have h1 : Tendsto (fun y : ℝ ↦ 1 + (Real.log (1 - c / y) - Real.log σ) / Real.log y)
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((hlog_c.sub tendsto_const_nhds).div_atTop Real.tendsto_log_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (max (c + σ) 1)] with y hy
    have hy1 : 1 < y := lt_of_le_of_lt (le_max_right _ _) hy
    have hy0 : 0 < y := lt_trans one_pos hy1
    have hyc : 0 < y - c := by linarith [lt_of_le_of_lt (le_max_left _ _) hy]
    have h1mc : 1 - c / y ≠ 0 := by
      rw [show 1 - c / y = (y - c) / y by field_simp [hy0.ne']]
      exact (div_pos hyc hy0).ne'
    rw [Real.log_div hyc.ne' hσ.ne', show y - c = y * (1 - c / y) by field_simp [hy0.ne'],
      Real.log_mul hy0.ne' h1mc]
    field_simp [(Real.log_pos hy1).ne']
    ring
  have hlog_pow : Tendsto
      (fun y : ℝ ↦ (Real.log ((y - c) / σ) / Real.log y) ^ (-(α + 1))) atTop (𝓝 1) := by
    have h := (Real.continuousAt_rpow_const 1 (-(α + 1)) (Or.inl one_ne_zero)).tendsto.comp
      hlog_ratio
    rwa [Real.one_rpow] at h
  have hprod : Tendsto (fun y : ℝ ↦ q ((y - c) / σ) * (q y)⁻¹ * (1 - c / y)⁻¹ *
      (Real.log ((y - c) / σ) / Real.log y) ^ (-(α + 1))) atTop (𝓝 (1 * 1 * 1 * 1)) :=
    (((htop.comp hu).mul hq_y).mul hlin).mul hlog_pow
  simp only [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max (c + σ) 1)] with y hy
  have hy1 : 1 < y := lt_of_le_of_lt (le_max_right _ _) hy
  have hy0 : 0 < y := lt_trans one_pos hy1
  have hsub1 : 1 < (y - c) / σ :=
    (one_lt_div hσ).mpr (by linarith [lt_of_le_of_lt (le_max_left _ _) hy])
  have hsub0 : 0 < (y - c) / σ := lt_trans one_pos hsub1
  have hlog_y : 0 < Real.log y := Real.log_pos hy1
  have hlog_sub : 0 < Real.log ((y - c) / σ) := Real.log_pos hsub1
  have hlin_eq : (1 - c / y)⁻¹ = σ⁻¹ * ((y - c) / σ) ^ (-1 : ℝ) / y ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    have hyc : y - c ≠ 0 := by linarith [lt_of_le_of_lt (le_max_left _ _) hy]
    field_simp [hσ.ne', hy0.ne', hyc]
  simp only [q, one_mul, abs_of_pos hy0, abs_of_pos hsub0, inv_div]
  rw [hlin_eq, Real.div_rpow hlog_sub.le hlog_y.le (-(α + 1))]
  field_simp [(hf.pos y).ne', hCf.ne', (Real.rpow_pos_of_pos hsub0 _).ne',
    (Real.rpow_pos_of_pos hy0 _).ne', (Real.rpow_pos_of_pos hlog_sub _).ne',
    (Real.rpow_pos_of_pos hlog_y _).ne']

private lemma tendsto_scaled_errorPDF_div_shift_atTop {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) (c : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ ↦ (σ⁻¹ * f ((y - c) / σ)) / (t.scaleFactor σ * f y)) atTop (𝓝 1) := by
  cases t with
  | regularlyVarying _ _ => exact tendsto_scaled_regVar_div_shift_atTop hf c hσ
  | logRegularlyVarying _ _ => exact tendsto_scaled_logRegVar_div_shift_atTop hf c hσ

/-- Right-tail scaled-density limit: for any heavy-tailed error PDF `f`, predictor `x`, regression
vector `β`, and scale `σ > 0`, `(σ⁻¹ * f ((y - x ⬝ᵥ β) / σ)) / (t.scaleFactor σ * f y) → 1`
as `y → +∞`. -/
theorem tendsto_scaled_errorPDF_div_atTop {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) {p : ℕ} (x β : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ ↦ (σ⁻¹ * f ((y - x ⬝ᵥ β) / σ)) / (t.scaleFactor σ * f y))
      atTop (𝓝 1) :=
  tendsto_scaled_errorPDF_div_shift_atTop hf (x ⬝ᵥ β) hσ

/-- Left-tail scaled-density limit: for any heavy-tailed error PDF `f`, predictor `x`, regression
vector `β`, and scale `σ > 0`, `(σ⁻¹ * f ((y - x ⬝ᵥ β) / σ)) / (t.scaleFactor σ * f y) → 1`
as `y → -∞`. -/
theorem tendsto_scaled_errorPDF_div_atBot {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) {p : ℕ} (x β : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ ↦ (σ⁻¹ * f ((y - x ⬝ᵥ β) / σ)) / (t.scaleFactor σ * f y))
      atBot (𝓝 1) := by
  have h := (tendsto_scaled_errorPDF_div_shift_atTop hf (-(x ⬝ᵥ β)) hσ).comp
    tendsto_neg_atBot_atTop
  refine h.congr fun y ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show (-y - -(x ⬝ᵥ β)) / σ = -((y - x ⬝ᵥ β) / σ) by ring, hf.neg, hf.neg]

/-- Scaled-density limit along any path `y : ℝ → ℝ` with `|y ω| → +∞` as `ω → +∞` (covering
both positive and negative outlier signs):
`(σ⁻¹ * f ((y ω - x ⬝ᵥ β) / σ)) / (t.scaleFactor σ * f (y ω)) → 1`. -/
theorem tendsto_scaled_errorPDF_div_of_tendsto_abs {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) {p : ℕ} (x β : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {y : ℝ → ℝ} (hy : Tendsto (fun ω ↦ |y ω|) atTop atTop) :
    Tendsto (fun ω : ℝ ↦ (σ⁻¹ * f ((y ω - x ⬝ᵥ β) / σ)) / (t.scaleFactor σ * f (y ω)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_nhds.mp
    (tendsto_scaled_errorPDF_div_atTop hf x β hσ) ε hε).exists_forall_of_atTop
  obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp (tendsto_scaled_errorPDF_div_atBot hf x β hσ) ε hε)
  filter_upwards [hy.eventually_ge_atTop (max M₁ (-M₂))] with ω hω
  rcases le_total 0 (y ω) with hy0 | hy0
  · exact hM₁ _ (by linarith [le_max_left M₁ (-M₂), abs_of_nonneg hy0])
  · exact hM₂ _ (by linarith [le_max_right M₁ (-M₂), abs_of_nonpos hy0])

/-! ### 5. Sample-Size Condition (`\label{ass:sample_size}`) and Lemmas 1–2 -/

/-- Outlier-count sample-size condition for sample size `n` and outlier index set
`O : Finset (Fin n)`: `α * |O| < |Oᶜ|` for regularly varying tails, and `|O| ≤ |Oᶜ|` for
log-regularly varying tails. -/
def ErrorTailType.SampleSizeCondition (t : ErrorTailType) (n : ℕ) (O : Finset (Fin n)) : Prop :=
  match t with
  | .regularlyVarying _ α => α * (O.card : ℝ) < ((Finset.univ \ O).card : ℝ)
  | .logRegularlyVarying _ _ => O.card ≤ (Finset.univ \ O).card

/-- Evaluation of `ErrorTailType.SampleSizeCondition` on `.regularlyVarying Cf α`. -/
@[simp, grind =]
theorem ErrorTailType.sampleSizeCondition_regularlyVarying (Cf α : ℝ) (n : ℕ)
    (O : Finset (Fin n)) :
    (ErrorTailType.regularlyVarying Cf α).SampleSizeCondition n O ↔
      α * (O.card : ℝ) < ((Finset.univ \ O).card : ℝ) :=
  Iff.rfl

/-- Evaluation of `ErrorTailType.SampleSizeCondition` on `.logRegularlyVarying Cf α`. -/
@[simp, grind =]
theorem ErrorTailType.sampleSizeCondition_logRegularlyVarying (Cf α : ℝ) (n : ℕ)
    (O : Finset (Fin n)) :
    (ErrorTailType.logRegularlyVarying Cf α).SampleSizeCondition n O ↔
      O.card ≤ (Finset.univ \ O).card :=
  Iff.rfl

private lemma card_sdiff_add_card {n : ℕ} (O : Finset (Fin n)) :
    (Finset.univ \ O).card + O.card = n := by
  simpa using Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) O

/-- Equivalence of `ErrorTailType.SampleSizeCondition` with the outlier-proportion bound
`|O| / n < 1 / (α + 1)` in the regularly varying case for `0 < n` and `0 < α`. -/
theorem ErrorTailType.sampleSizeCondition_regularlyVarying_iff_div_lt {Cf α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) (O : Finset (Fin n)) :
    (ErrorTailType.regularlyVarying Cf α).SampleSizeCondition n O ↔
      (O.card : ℝ) / n < 1 / (α + 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ((Finset.univ \ O).card : ℝ) = n - O.card := by
    have h : ((Finset.univ \ O).card : ℝ) + O.card = n := by exact_mod_cast card_sdiff_add_card O
    linarith
  rw [sampleSizeCondition_regularlyVarying, hsum, div_lt_div_iff₀ hn' (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Equivalence of `ErrorTailType.SampleSizeCondition` with the outlier-proportion bound
`|O| / n ≤ 1 / 2` in the log-regularly varying case for `0 < n`. -/
theorem ErrorTailType.sampleSizeCondition_logRegularlyVarying_iff_div_le (Cf α : ℝ)
    {n : ℕ} (hn : 0 < n) (O : Finset (Fin n)) :
    (ErrorTailType.logRegularlyVarying Cf α).SampleSizeCondition n O ↔
      (O.card : ℝ) / n ≤ 1 / 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ((Finset.univ \ O).card : ℝ) = n - O.card := by
    have h : ((Finset.univ \ O).card : ℝ) + O.card = n := by exact_mod_cast card_sdiff_add_card O
    linarith
  rw [sampleSizeCondition_logRegularlyVarying, div_le_div_iff₀ hn' (by norm_num)]
  constructor <;> intro h
  · have h' : (O.card : ℝ) ≤ (Finset.univ \ O).card := Nat.cast_le.mpr h
    linarith
  · rw [← @Nat.cast_le ℝ]; linarith

private lemma errorPDF_mul_regVar_lower {f : ℝ → ℝ} {Cf α y₀ : ℝ} (hy₀ : 0 < y₀)
    (hbounds : ∀ y, y₀ ≤ |y| →
      (1 - 1 / 2) * (Cf * |y| ^ (-(α + 1))) < f y ∧
        f y < (1 + 1 / 2) * (Cf * |y| ^ (-(α + 1))))
    {bᵢ ω : ℝ} (hbᵢ : 1 ≤ bᵢ) (hω : y₀ ≤ ω) :
    (1 / 2 : ℝ) * (Cf * (2 * bᵢ * ω) ^ (-(α + 1))) < f (2 * bᵢ * ω) := by
  have hge : y₀ ≤ 2 * bᵢ * ω := by nlinarith
  have hpos : 0 < 2 * bᵢ * ω := lt_of_lt_of_le hy₀ hge
  have h := (hbounds (2 * bᵢ * ω) (by rwa [abs_of_pos hpos])).1
  rw [abs_of_pos hpos] at h
  norm_num at h ⊢
  exact h

private lemma prod_inv_errorPDF_regVar_le {f : ℝ → ℝ} {Cf α : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.regularlyVarying Cf α))
    {n : ℕ} {O : Finset (Fin n)} {b : Fin n → ℝ} (hb : ∀ i ∈ O, 1 ≤ b i) :
    ∃ y₀ > 0, ∀ ω ≥ max y₀ 1,
      ∏ i ∈ O, (f (2 * b i * ω))⁻¹ ≤
        (∏ i ∈ O, (2 * Cf⁻¹ * (2 * b i) ^ (α + 1))) * ω ^ ((O.card : ℝ) * (α + 1)) := by
  obtain ⟨hCf, _, _, _⟩ := hf.tail
  obtain ⟨y₀, hy₀, hbounds⟩ := hf.eventually_bounds_regVar (δ := 1 / 2) one_half_pos
  refine ⟨y₀, hy₀, fun ω hω ↦ ?_⟩
  have hωy₀ : y₀ ≤ ω := le_trans (le_max_left _ _) hω
  have hω0 : 0 < ω := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hω)
  calc ∏ i ∈ O, (f (2 * b i * ω))⁻¹
      ≤ ∏ i ∈ O, ((2 * Cf⁻¹ * (2 * b i) ^ (α + 1)) * ω ^ (α + 1)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (hf.nonneg _)) fun i hi ↦ ?_
        have hbi : 1 ≤ b i := hb i hi
        have h2biω_pos : 0 < 2 * b i * ω := by nlinarith
        have hf_den := errorPDF_mul_regVar_lower hy₀ hbounds hbi hωy₀
        rw [inv_le_iff_one_le_mul₀ (hf.pos _)]
        have hid : ((2 * Cf⁻¹ * (2 * b i) ^ (α + 1)) * ω ^ (α + 1)) *
            ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-(α + 1)))) = 1 := by
          rw [Real.rpow_neg h2biω_pos.le, Real.mul_rpow (by positivity) hω0.le]
          field_simp [hCf.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 2 * b i) (α + 1)).ne',
            (Real.rpow_pos_of_pos hω0 (α + 1)).ne']
        calc (1 : ℝ) = ((2 * Cf⁻¹ * (2 * b i) ^ (α + 1)) * ω ^ (α + 1)) *
              ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-(α + 1)))) := hid.symm
          _ ≤ _ := by gcongr
    _ = (∏ i ∈ O, (2 * Cf⁻¹ * (2 * b i) ^ (α + 1))) * (ω ^ (α + 1)) ^ O.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = (∏ i ∈ O, (2 * Cf⁻¹ * (2 * b i) ^ (α + 1))) * ω ^ ((O.card : ℝ) * (α + 1)) := by
        rw [← Real.rpow_natCast (ω ^ (α + 1)) O.card, ← Real.rpow_mul hω0.le, mul_comm (α + 1)]

private lemma errorPDF_mul_logRegVar_lower {f : ℝ → ℝ} {Cf α y₀ : ℝ} (hy₀ : 1 < y₀)
    (hbounds : ∀ y, y₀ ≤ |y| →
      (1 - 1 / 2) * (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))) < f y ∧
        f y < (1 + 1 / 2) * (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))))
    {bᵢ ω : ℝ} (hbᵢ : 1 ≤ bᵢ) (hω : y₀ ≤ ω) :
    (1 / 2 : ℝ) * (Cf * (2 * bᵢ * ω) ^ (-1 : ℝ) * (Real.log (2 * bᵢ * ω)) ^ (-(α + 1))) <
      f (2 * bᵢ * ω) := by
  have hge : y₀ ≤ 2 * bᵢ * ω := by nlinarith
  have hpos : 0 < 2 * bᵢ * ω := lt_trans zero_lt_one (lt_of_lt_of_le hy₀ hge)
  have h := (hbounds (2 * bᵢ * ω) (by rwa [abs_of_pos hpos])).1
  rw [abs_of_pos hpos] at h
  norm_num at h ⊢
  exact h

private lemma log_two_mul_le_two_mul_log {n : ℕ} {O : Finset (Fin n)} {b : Fin n → ℝ}
    (hb : ∀ i ∈ O, 1 ≤ b i) {ω : ℝ} (hω0 : 0 < ω) (hωB : 2 * (1 + ∑ i ∈ O, b i) ≤ ω)
    {i : Fin n} (hi : i ∈ O) :
    Real.log (2 * b i * ω) ≤ 2 * Real.log ω := by
  have hbi : 1 ≤ b i := hb i hi
  have hbi_le : b i ≤ ∑ j ∈ O, b j :=
    Finset.single_le_sum (fun j hj ↦ le_trans zero_le_one (hb j hj)) hi
  rw [Real.log_mul (by positivity) hω0.ne']
  linarith [Real.log_le_log (by positivity : 0 < 2 * b i) (by linarith : 2 * b i ≤ ω)]

private lemma prod_inv_errorPDF_logRegVar_le {f : ℝ → ℝ} {Cf α : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.logRegularlyVarying Cf α))
    {n : ℕ} {O : Finset (Fin n)} {b : Fin n → ℝ} (hb : ∀ i ∈ O, 1 ≤ b i) :
    ∃ y₀ > 1, ∀ ω ≥ max y₀ (2 * (1 + ∑ i ∈ O, b i)),
      ∏ i ∈ O, (f (2 * b i * ω))⁻¹ ≤
        (∏ i ∈ O, (4 * Cf⁻¹ * b i * 2 ^ (α + 1))) * ω ^ O.card *
          (Real.log ω) ^ ((O.card : ℝ) * (α + 1)) := by
  obtain ⟨hCf, _, _, _⟩ := hf.tail
  obtain ⟨y₀, hy₀, hbounds⟩ := hf.eventually_bounds_logRegVar (δ := 1 / 2) one_half_pos
  refine ⟨y₀, hy₀, fun ω hω ↦ ?_⟩
  have hωy₀ : y₀ ≤ ω := le_trans (le_max_left _ _) hω
  have hωB : 2 * (1 + ∑ i ∈ O, b i) ≤ ω := le_trans (le_max_right _ _) hω
  have hω1 : 1 < ω := lt_of_lt_of_le hy₀ hωy₀
  have hω0 : 0 < ω := lt_trans one_pos hω1
  have hlogω : 0 < Real.log ω := Real.log_pos hω1
  calc ∏ i ∈ O, (f (2 * b i * ω))⁻¹
      ≤ ∏ i ∈ O, ((4 * Cf⁻¹ * b i * 2 ^ (α + 1)) * ω * (Real.log ω) ^ (α + 1)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (hf.nonneg _)) fun i hi ↦ ?_
        have hbi : 1 ≤ b i := hb i hi
        have hlog_den : 0 < Real.log (2 * b i * ω) :=
          Real.log_pos (lt_of_lt_of_le hy₀ (by nlinarith))
        have hf_den := errorPDF_mul_logRegVar_lower hy₀ hbounds hbi hωy₀
        have hpow_le : (Real.log (2 * b i * ω)) ^ (α + 1) ≤
            2 ^ (α + 1) * (Real.log ω) ^ (α + 1) := by
          rw [← Real.mul_rpow (by norm_num) hlogω.le]
          exact Real.rpow_le_rpow hlog_den.le (log_two_mul_le_two_mul_log hb hω0 hωB hi)
            (by linarith)
        have hinv_le : (f (2 * b i * ω))⁻¹ ≤
            (4 * Cf⁻¹ * b i) * ω * (Real.log (2 * b i * ω)) ^ (α + 1) := by
          rw [inv_le_iff_one_le_mul₀ (hf.pos _)]
          have hl0 : (Real.log (2 * b i * ω)) ^ (α + 1) ≠ 0 :=
            (Real.rpow_pos_of_pos hlog_den _).ne'
          have hid : ((4 * Cf⁻¹ * b i) * ω * (Real.log (2 * b i * ω)) ^ (α + 1)) *
              ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-1 : ℝ) *
                (Real.log (2 * b i * ω)) ^ (-(α + 1)))) = 1 := by
            rw [Real.rpow_neg_one, Real.rpow_neg hlog_den.le]
            field_simp [hCf.ne', (lt_of_lt_of_le one_pos hbi).ne', hω0.ne', hl0]
            rw [show b i * ω * 2 = 2 * b i * ω by ring, mul_div_cancel_right₀ _ hl0]
            norm_num
          calc (1 : ℝ) = ((4 * Cf⁻¹ * b i) * ω * (Real.log (2 * b i * ω)) ^ (α + 1)) *
                ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-1 : ℝ) *
                  (Real.log (2 * b i * ω)) ^ (-(α + 1)))) := hid.symm
            _ ≤ _ := by gcongr
        calc (f (2 * b i * ω))⁻¹
            ≤ (4 * Cf⁻¹ * b i) * ω * (Real.log (2 * b i * ω)) ^ (α + 1) := hinv_le
          _ ≤ (4 * Cf⁻¹ * b i) * ω * (2 ^ (α + 1) * (Real.log ω) ^ (α + 1)) := by gcongr
          _ = (4 * Cf⁻¹ * b i * 2 ^ (α + 1)) * ω * (Real.log ω) ^ (α + 1) := by ring
    _ = (∏ i ∈ O, (4 * Cf⁻¹ * b i * 2 ^ (α + 1))) * ω ^ O.card *
          ((Real.log ω) ^ (α + 1)) ^ O.card := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = (∏ i ∈ O, (4 * Cf⁻¹ * b i * 2 ^ (α + 1))) * ω ^ O.card *
          (Real.log ω) ^ ((O.card : ℝ) * (α + 1)) := by
        congr 1
        rw [← Real.rpow_natCast ((Real.log ω) ^ (α + 1)) O.card, ← Real.rpow_mul hlogω.le,
          mul_comm (α + 1)]

private lemma exists_dom_bound_lemma1_regVar {f : ℝ → ℝ} {Cf α : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.regularlyVarying Cf α))
    {n : ℕ} {O : Finset (Fin n)} (hO : α * (O.card : ℝ) < ((Finset.univ \ O).card : ℝ))
    {b : Fin n → ℝ} (hb : ∀ i ∈ O, 1 ≤ b i) :
    ∃ C₂ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ ω₀ : ℝ, ∀ ω ≥ ω₀, ∀ σ > 0,
      (σ ^ α) ^ O.card * σ⁻¹ ^ (Finset.univ \ O).card *
        (∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * f (2 * b i * ω))) ≤
        C₂ * (σ ^ (-κ) + 1) := by
  obtain ⟨C, _, hfbdd⟩ := hf.bdd
  obtain ⟨hCf, _, _, _⟩ := hf.tail
  set κ : ℝ := ((Finset.univ \ O).card : ℝ) - α * (O.card : ℝ)
  have hκ : 0 < κ := sub_pos.mpr hO
  obtain ⟨y₀, hy₀, hbounds⟩ := hf.eventually_bounds_regVar (δ := 1 / 2) one_half_pos
  let M : Fin n → ℝ := fun i ↦
    max (3 * (4 * b i) ^ (α + 1)) (2 * (C / Cf) * (4 * b i * y₀) ^ (α + 1))
  set C₂ : ℝ := ∏ i ∈ O, M i
  have hC₂_pos : 0 < C₂ := Finset.prod_pos fun i hi ↦ by
    have hbi : 0 < b i := lt_of_lt_of_le one_pos (hb i hi)
    exact lt_max_of_lt_left (by positivity)
  refine ⟨C₂, hC₂_pos, κ, hκ, max y₀ 1, fun ω hω σ hσ ↦ ?_⟩
  have hωy₀ : y₀ ≤ ω := le_trans (le_max_left _ _) hω
  have hω0 : 0 < ω := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hω)
  have hpre : (σ ^ α) ^ O.card * σ⁻¹ ^ (Finset.univ \ O).card = σ ^ (-κ) := by
    rw [← Real.rpow_natCast (σ ^ α) O.card, ← Real.rpow_mul hσ.le, ← Real.rpow_neg_one σ,
      ← Real.rpow_natCast (σ ^ (-1 : ℝ)) (Finset.univ \ O).card, ← Real.rpow_mul hσ.le,
      ← Real.rpow_add hσ]
    congr 1; simp only [κ]; ring
  have hprod_le : ∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * f (2 * b i * ω)) ≤ C₂ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le)
      (hf.nonneg _)) (mul_nonneg (Real.rpow_pos_of_pos hσ α).le (hf.nonneg _))) fun i hi ↦ ?_
    have hbi : 1 ≤ b i := hb i hi
    have h2biω_pos : 0 < 2 * b i * ω := by nlinarith
    have hf_den := errorPDF_mul_regVar_lower hy₀ hbounds hbi hωy₀
    have hstep1 : (σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * f (2 * b i * ω)) ≤
        2 * ((σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * (Cf * (2 * b i * ω) ^ (-(α + 1))))) := by
      have h1 : σ ^ α * ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-(α + 1)))) ≤
          σ ^ α * f (2 * b i * ω) :=
        mul_le_mul_of_nonneg_left hf_den.le (Real.rpow_pos_of_pos hσ α).le
      have h2 : (σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * f (2 * b i * ω)) ≤
          (σ⁻¹ * f (ω / (2 * σ))) /
            (σ ^ α * ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-(α + 1))))) :=
        div_le_div_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hσ.le) (hf.nonneg _))
          (mul_pos (Real.rpow_pos_of_pos hσ α)
            (by positivity : 0 < (1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-(α + 1))))) h1
      linarith [show (σ⁻¹ * f (ω / (2 * σ))) /
          (σ ^ α * ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-(α + 1))))) =
          2 * ((σ⁻¹ * f (ω / (2 * σ))) /
            (σ ^ α * (Cf * (2 * b i * ω) ^ (-(α + 1))))) by ring]
    rcases le_or_gt y₀ (ω / (2 * σ)) with hcase | hcase
    · have hsub_pos : 0 < ω / (2 * σ) := lt_of_lt_of_le hy₀ hcase
      have hf_num := (hbounds (ω / (2 * σ)) (by rwa [abs_of_pos hsub_pos])).2
      rw [abs_of_pos hsub_pos, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at hf_num
      have h4bi : (4 * b i) ^ (α + 1) =
          ((2 * b i * ω) / (ω / (2 * σ))) ^ (α + 1) * σ ^ (-(α + 1)) := by
        rw [show (2 * b i * ω) / (ω / (2 * σ)) = (4 * b i) * σ by
            field_simp [hω0.ne', hσ.ne']; ring,
          Real.mul_rpow (by positivity) hσ.le, mul_assoc, ← Real.rpow_add hσ, add_neg_cancel,
          Real.rpow_zero, mul_one]
      have hid : 2 * ((σ⁻¹ * ((3 / 2 : ℝ) * (Cf * (ω / (2 * σ)) ^ (-(α + 1))))) /
            (σ ^ α * (Cf * (2 * b i * ω) ^ (-(α + 1))))) = 3 * (4 * b i) ^ (α + 1) := by
        rw [h4bi, Real.div_rpow h2biω_pos.le hsub_pos.le, Real.rpow_neg hsub_pos.le,
          Real.rpow_neg h2biω_pos.le, Real.rpow_neg hσ.le,
          show σ ^ (α + 1) = σ * σ ^ α by rw [Real.rpow_add hσ, Real.rpow_one, mul_comm]]
        field_simp [hσ.ne', hCf.ne', (Real.rpow_pos_of_pos hsub_pos (α + 1)).ne',
          (Real.rpow_pos_of_pos h2biω_pos (α + 1)).ne', (Real.rpow_pos_of_pos hσ α).ne']
      have hnum : σ⁻¹ * f (ω / (2 * σ)) ≤
          σ⁻¹ * ((3 / 2 : ℝ) * (Cf * (ω / (2 * σ)) ^ (-(α + 1)))) :=
        mul_le_mul_of_nonneg_left hf_num.le (inv_nonneg.mpr hσ.le)
      have hdiv : (σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * (Cf * (2 * b i * ω) ^ (-(α + 1)))) ≤
          (σ⁻¹ * ((3 / 2 : ℝ) * (Cf * (ω / (2 * σ)) ^ (-(α + 1))))) /
            (σ ^ α * (Cf * (2 * b i * ω) ^ (-(α + 1)))) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      exact hstep1.trans ((le_trans (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hid.le).trans
        (le_max_left _ _))
    · have hsig_lt : σ⁻¹ < 2 * y₀ / ω := by
        rw [inv_eq_one_div, div_lt_div_iff₀ hσ hω0]
        linarith [(div_lt_iff₀ (by positivity : 0 < 2 * σ)).mp hcase]
      have hsig_pow : σ⁻¹ / σ ^ α ≤ (2 * y₀ / ω) ^ (α + 1) := by
        have h1 : σ⁻¹ / σ ^ α = σ⁻¹ ^ (α + 1) := by
          rw [Real.inv_rpow hσ.le, ← Real.rpow_neg hσ.le, ← Real.rpow_neg_one, div_eq_mul_inv,
            ← Real.rpow_neg hσ.le, ← Real.rpow_add hσ]
          congr 1; ring
        exact h1 ▸ Real.rpow_le_rpow (inv_nonneg.mpr hσ.le) hsig_lt.le (by linarith)
      have hid : 2 * (((2 * y₀ / ω) ^ (α + 1) * C) / (Cf * (2 * b i * ω) ^ (-(α + 1)))) =
          2 * (C / Cf) * (4 * b i * y₀) ^ (α + 1) := by
        have h4 : (4 * b i * y₀) ^ (α + 1) = (2 * y₀) ^ (α + 1) * (2 * b i) ^ (α + 1) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
        rw [h4, Real.div_rpow (by positivity) hω0.le, Real.rpow_neg h2biω_pos.le,
          Real.mul_rpow (by positivity) hω0.le]
        field_simp [hCf.ne', (Real.rpow_pos_of_pos hω0 (α + 1)).ne']
      have hdiv : (σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * (Cf * (2 * b i * ω) ^ (-(α + 1)))) ≤
          ((2 * y₀ / ω) ^ (α + 1) * C) / (Cf * (2 * b i * ω) ^ (-(α + 1))) := by
        rw [show (σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * (Cf * (2 * b i * ω) ^ (-(α + 1)))) =
          ((σ⁻¹ / σ ^ α) * f (ω / (2 * σ))) / (Cf * (2 * b i * ω) ^ (-(α + 1))) by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul hsig_pow (hfbdd _) (hf.nonneg _) (by positivity)) (by positivity)
      exact hstep1.trans ((le_trans (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hid.le).trans
        (le_max_right _ _))
  rw [hpre]
  calc σ ^ (-κ) * ∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / (σ ^ α * f (2 * b i * ω))
      ≤ σ ^ (-κ) * C₂ := mul_le_mul_of_nonneg_left hprod_le (Real.rpow_pos_of_pos hσ _).le
    _ ≤ C₂ * (σ ^ (-κ) + 1) := by nlinarith [Real.rpow_pos_of_pos hσ (-κ)]

private lemma exists_dom_bound_lemma1_logRegVar_smallSigma {f : ℝ → ℝ} {Cf α y₀ ω σ : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.logRegularlyVarying Cf α))
    (hy₀ : 1 < y₀) (hω0 : 0 < ω) (hσ : 0 < σ) (hωq_ge : y₀ ≤ ω ^ (1 / 4 : ℝ))
    (hωy₀ : y₀ ≤ ω) (hcase : ω ^ (1 / 4 : ℝ) ≤ ω / (2 * σ))
    (hbounds : ∀ y, y₀ ≤ |y| →
      (1 - 1 / 2) * (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))) < f y ∧
        f y < (1 + 1 / 2) * (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))))
    {n : ℕ} {O : Finset (Fin n)} {b : Fin n → ℝ} (hb : ∀ i ∈ O, 1 ≤ b i)
    (hωB : 2 * (1 + ∑ i ∈ O, b i) ≤ ω) :
    ∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / f (2 * b i * ω) ≤
      ∏ i ∈ O, (3 * (4 * b i) * 8 ^ (α + 1)) := by
  obtain ⟨hCf, hα, _, _⟩ := hf.tail
  have hω1 : 1 < ω := lt_of_lt_of_le hy₀ hωy₀
  have hlogω : 0 < Real.log ω := Real.log_pos hω1
  have hsub1 : 1 < ω / (2 * σ) := lt_of_lt_of_le hy₀ (le_trans hωq_ge hcase)
  have hsub0 : 0 < ω / (2 * σ) := lt_trans one_pos hsub1
  have hlog_sub : 0 < Real.log (ω / (2 * σ)) := Real.log_pos hsub1
  have hlog_sub_lb : (1 / 4 : ℝ) * Real.log ω ≤ Real.log (ω / (2 * σ)) := by
    rw [← Real.log_rpow hω0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hω0 _) hcase
  refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le)
    (hf.nonneg _)) (hf.nonneg _)) fun i hi ↦ ?_
  have hbi : 1 ≤ b i := hb i hi
  have h2biω_ge : y₀ ≤ 2 * b i * ω := by nlinarith
  have h2biω_pos : 0 < 2 * b i * ω := lt_trans zero_lt_one (lt_of_lt_of_le hy₀ h2biω_ge)
  have hlog_den : 0 < Real.log (2 * b i * ω) := Real.log_pos (lt_of_lt_of_le hy₀ h2biω_ge)
  have hsub_ge : y₀ ≤ ω / (2 * σ) := le_trans hωq_ge hcase
  have hf_num := (hbounds (ω / (2 * σ)) (by rwa [abs_of_pos hsub0])).2
  rw [abs_of_pos hsub0] at hf_num
  have hf_den := errorPDF_mul_logRegVar_lower hy₀ hbounds hbi hωy₀
  have hdiv : (σ⁻¹ * f (ω / (2 * σ))) / f (2 * b i * ω) ≤
      (σ⁻¹ * ((1 + 1 / 2 : ℝ) *
        (Cf * (ω / (2 * σ)) ^ (-1 : ℝ) * (Real.log (ω / (2 * σ))) ^ (-(α + 1))))) /
      ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-1 : ℝ) * (Real.log (2 * b i * ω)) ^ (-(α + 1)))) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hf_num.le (inv_nonneg.mpr hσ.le))
      (by positivity) hf_den.le
  have hid : (σ⁻¹ * ((1 + 1 / 2 : ℝ) *
        (Cf * (ω / (2 * σ)) ^ (-1 : ℝ) * (Real.log (ω / (2 * σ))) ^ (-(α + 1))))) /
      ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-1 : ℝ) * (Real.log (2 * b i * ω)) ^ (-(α + 1)))) =
      3 * ((4 * b i) * (Real.log (2 * b i * ω) / Real.log (ω / (2 * σ))) ^ (α + 1)) := by
    rw [Real.div_rpow hlog_den.le hlog_sub.le, Real.rpow_neg hlog_sub.le,
      Real.rpow_neg hlog_den.le, Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp [hCf.ne', hσ.ne', hω0.ne', (Real.rpow_pos_of_pos hlog_sub (α + 1)).ne',
      (Real.rpow_pos_of_pos hlog_den (α + 1)).ne']
    ring
  have hlog_pow_le : (Real.log (2 * b i * ω) / Real.log (ω / (2 * σ))) ^ (α + 1) ≤
      8 ^ (α + 1) := by
    refine Real.rpow_le_rpow (div_nonneg hlog_den.le hlog_sub.le) ?_ (by linarith)
    calc Real.log (2 * b i * ω) / Real.log (ω / (2 * σ))
        ≤ (2 * Real.log ω) / ((1 / 4 : ℝ) * Real.log ω) :=
          div_le_div₀ (by positivity) (log_two_mul_le_two_mul_log hb hω0 hωB hi)
            (by positivity) hlog_sub_lb
      _ = 8 := by field_simp [hlogω.ne']; norm_num
  have hmul := mul_le_mul_of_nonneg_left hlog_pow_le (by positivity : 0 ≤ 3 * (4 * b i))
  exact (hdiv.trans_eq hid).trans (le_of_eq_of_le (by ring) hmul)

private lemma exists_dom_bound_lemma1_logRegVar_largeSigma {f : ℝ → ℝ} {Cf α C y₀ ω σ : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.logRegularlyVarying Cf α)) (hfbdd : ∀ y, f y ≤ C)
    (hy₀ : 1 < y₀) (hω16 : 16 ≤ ω) (hωy₀ : y₀ ≤ ω) (hσ : 0 < σ)
    (hcase : ω / (2 * σ) < ω ^ (1 / 4 : ℝ))
    (hlog_bnd : (Real.log ω) ^ (α + 1) / ω ^ (1 / 2 : ℝ) ≤ 1)
    (hbounds : ∀ y, y₀ ≤ |y| →
      (1 - 1 / 2) * (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))) < f y ∧
        f y < (1 + 1 / 2) * (Cf * |y| ^ (-1 : ℝ) * (Real.log |y|) ^ (-(α + 1))))
    {n : ℕ} {O : Finset (Fin n)} (hO_le : O.card ≤ (Finset.univ \ O).card)
    {b : Fin n → ℝ} (hb : ∀ i ∈ O, 1 ≤ b i) (hωB : 2 * (1 + ∑ i ∈ O, b i) ≤ ω) :
    σ⁻¹ ^ (Finset.univ \ O).card * ∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / f (2 * b i * ω) ≤
      ∏ i ∈ O, ((16 * b i * C / Cf) * 2 ^ (α + 1)) := by
  obtain ⟨hCf, hα, _, _⟩ := hf.tail
  have hC : 0 < C := lt_of_lt_of_le (hf.pos 0) (hfbdd 0)
  have hω1 : 1 < ω := lt_of_lt_of_le (by norm_num) hω16
  have hω0 : 0 < ω := lt_trans one_pos hω1
  have hlogω : 0 < Real.log ω := Real.log_pos hω1
  have hsig_inv_lt : σ⁻¹ < 2 * ω ^ (-(3 / 4 : ℝ)) := by
    have h2 : ω < ω ^ (1 / 4 : ℝ) * (2 * σ) := (div_lt_iff₀ (by positivity)).mp hcase
    have h3 : σ⁻¹ < 2 * ω ^ (1 / 4 : ℝ) / ω := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hσ hω0]; linarith
    refine h3.trans_eq ?_
    rw [show -(3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hω0, Real.rpow_one]; ring
  have hsig_inv_le1 : σ⁻¹ ≤ 1 := by
    have h1 : (8 : ℝ) = (16 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpow : (8 : ℝ) ≤ ω ^ (3 / 4 : ℝ) := h1 ▸ Real.rpow_le_rpow (by norm_num) hω16 (by norm_num)
    refine hsig_inv_lt.le.trans ?_
    rw [Real.rpow_neg hω0.le, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  have hsig_sq_le : σ⁻¹ ^ 2 ≤ 4 * ω ^ (-(3 / 2 : ℝ)) := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr hσ.le) hsig_inv_lt.le 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (ω ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul hω0.le]; norm_num
  have hsplit : σ⁻¹ ^ (Finset.univ \ O).card =
      σ⁻¹ ^ ((Finset.univ \ O).card - O.card) * ∏ _i ∈ O, σ⁻¹ := by
    rw [Finset.prod_const, ← pow_add, Nat.sub_add_cancel hO_le]
  have hrew : σ⁻¹ ^ (Finset.univ \ O).card * ∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / f (2 * b i * ω) =
      σ⁻¹ ^ ((Finset.univ \ O).card - O.card) *
        ∏ i ∈ O, (σ⁻¹ * (σ⁻¹ * f (ω / (2 * σ))) / f (2 * b i * ω)) := by
    rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hrew]
  refine (mul_le_mul (pow_le_one₀ (inv_nonneg.mpr hσ.le) hsig_inv_le1) ?_
    (Finset.prod_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le)
      (mul_nonneg (inv_nonneg.mpr hσ.le) (hf.nonneg _))) (hf.nonneg _))
    zero_le_one).trans_eq (one_mul _)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le)
    (mul_nonneg (inv_nonneg.mpr hσ.le) (hf.nonneg _))) (hf.nonneg _)) fun i hi ↦ ?_
  have hbi : 1 ≤ b i := hb i hi
  have hlog_den : 0 < Real.log (2 * b i * ω) := Real.log_pos (lt_of_lt_of_le hy₀ (by nlinarith))
  have hf_den := errorPDF_mul_logRegVar_lower hy₀ hbounds hbi hωy₀
  have hnum_le : σ⁻¹ * (σ⁻¹ * f (ω / (2 * σ))) ≤ (4 * ω ^ (-(3 / 2 : ℝ))) * C := by
    rw [← mul_assoc, ← sq σ⁻¹]
    exact mul_le_mul hsig_sq_le (hfbdd _) (hf.nonneg _) (by positivity)
  have hdiv : (σ⁻¹ * (σ⁻¹ * f (ω / (2 * σ)))) / f (2 * b i * ω) ≤
      ((4 * ω ^ (-(3 / 2 : ℝ))) * C) /
        ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-1 : ℝ) * (Real.log (2 * b i * ω)) ^ (-(α + 1)))) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hf_den.le
  have hid : ((4 * ω ^ (-(3 / 2 : ℝ))) * C) /
        ((1 / 2 : ℝ) * (Cf * (2 * b i * ω) ^ (-1 : ℝ) * (Real.log (2 * b i * ω)) ^ (-(α + 1)))) =
      (16 * b i * C / Cf) * ((Real.log (2 * b i * ω)) ^ (α + 1) * ω ^ (-(1 / 2 : ℝ))) := by
    rw [Real.rpow_neg hlog_den.le, Real.rpow_neg_one, Real.rpow_neg hω0.le, Real.rpow_neg hω0.le,
      show ω ^ (3 / 2 : ℝ) = ω * ω ^ (1 / 2 : ℝ) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hω0, Real.rpow_one]]
    field_simp [hCf.ne', hω0.ne', (Real.rpow_pos_of_pos hω0 (1 / 2 : ℝ)).ne',
      (Real.rpow_pos_of_pos hlog_den (α + 1)).ne']
    ring
  have hlog_bound : (Real.log (2 * b i * ω)) ^ (α + 1) * ω ^ (-(1 / 2 : ℝ)) ≤ 2 ^ (α + 1) := by
    have h1 : (Real.log (2 * b i * ω)) ^ (α + 1) ≤ 2 ^ (α + 1) * (Real.log ω) ^ (α + 1) := by
      rw [← Real.mul_rpow (by norm_num) hlogω.le]
      exact Real.rpow_le_rpow hlog_den.le (log_two_mul_le_two_mul_log hb hω0 hωB hi) (by linarith)
    have h2 : (Real.log ω) ^ (α + 1) * ω ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rwa [Real.rpow_neg hω0.le, ← div_eq_mul_inv]
    calc (Real.log (2 * b i * ω)) ^ (α + 1) * ω ^ (-(1 / 2 : ℝ))
        ≤ (2 ^ (α + 1) * (Real.log ω) ^ (α + 1)) * ω ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = 2 ^ (α + 1) * ((Real.log ω) ^ (α + 1) * ω ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ 2 ^ (α + 1) * 1 := by gcongr
      _ = 2 ^ (α + 1) := mul_one _
  calc (σ⁻¹ * (σ⁻¹ * f (ω / (2 * σ)))) / f (2 * b i * ω)
      ≤ (16 * b i * C / Cf) * ((Real.log (2 * b i * ω)) ^ (α + 1) * ω ^ (-(1 / 2 : ℝ))) :=
        hdiv.trans_eq hid
    _ ≤ (16 * b i * C / Cf) * 2 ^ (α + 1) := by gcongr

private lemma exists_dom_bound_lemma1_logRegVar {f : ℝ → ℝ} {Cf α : ℝ}
    (hf : IsHeavyTailedErrorPDF f (.logRegularlyVarying Cf α))
    {n : ℕ} {O : Finset (Fin n)} (hO : O.card ≤ (Finset.univ \ O).card)
    {b : Fin n → ℝ} (hb : ∀ i ∈ O, 1 ≤ b i) :
    ∃ C₂ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ ω₀ : ℝ, ∀ ω ≥ ω₀, ∀ σ > 0,
      1 ^ O.card * σ⁻¹ ^ (Finset.univ \ O).card *
        (∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / (1 * f (2 * b i * ω))) ≤
        C₂ * (σ ^ (-κ) + 1) := by
  obtain ⟨C, hC, hfbdd⟩ := hf.bdd
  obtain ⟨hCf, hα, _, _⟩ := hf.tail
  set m : ℕ := (Finset.univ \ O).card
  by_cases hm : m = 0
  · have hO_empty : O = ∅ := by rw [← Finset.card_eq_zero]; omega
    refine ⟨1, one_pos, 1, one_pos, 0, fun ω _ σ hσ ↦ ?_⟩
    simp only [one_pow, one_mul, hO_empty, Finset.prod_empty, mul_one, hm, pow_zero]
    linarith [Real.rpow_pos_of_pos hσ (-1 : ℝ)]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  set κ : ℝ := (m : ℝ)
  have hκ : 0 < κ := Nat.cast_pos.mpr hm_pos
  obtain ⟨y₀, hy₀, hbounds⟩ := hf.eventually_bounds_logRegVar (δ := 1 / 2) one_half_pos
  have hlittle : Tendsto (fun ω : ℝ ↦ (Real.log ω) ^ (α + 1) / ω ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (α + 1) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  obtain ⟨ω₁, hω₁⟩ :=
    (hlittle.eventually_le_const (by norm_num : (0 : ℝ) < 1)).exists_forall_of_atTop
  set K₁ : ℝ := ∏ i ∈ O, (3 * (4 * b i) * 8 ^ (α + 1))
  set K₂ : ℝ := ∏ i ∈ O, ((16 * b i * C / Cf) * 2 ^ (α + 1))
  set C₂ : ℝ := max K₁ K₂
  have hK₁_pos : 0 < K₁ := Finset.prod_pos fun i hi ↦ by
    have hbi : 0 < b i := lt_of_lt_of_le one_pos (hb i hi); positivity
  refine ⟨C₂, lt_max_of_lt_left hK₁_pos, κ, hκ,
    max (max (y₀ ^ 4) 16) (max (2 * (1 + ∑ i ∈ O, b i)) ω₁), fun ω hω σ hσ ↦ ?_⟩
  have hωy₀4 : y₀ ^ 4 ≤ ω := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hω
  have hω16 : 16 ≤ ω := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hω
  have hωB : 2 * (1 + ∑ i ∈ O, b i) ≤ ω :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hω
  have hωω₁ : ω₁ ≤ ω := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hω
  have hω1 : 1 < ω := lt_of_lt_of_le (by norm_num) hω16
  have hω0 : 0 < ω := lt_trans one_pos hω1
  have hωq_ge : y₀ ≤ ω ^ (1 / 4 : ℝ) := by
    have hy₀_rpow : y₀ = (y₀ ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast y₀ 4, ← Real.rpow_mul (by linarith)]; norm_num
    exact hy₀_rpow ▸ Real.rpow_le_rpow (by positivity) hωy₀4 (by norm_num)
  have hωy₀ : y₀ ≤ ω := hωq_ge.trans
    ((Real.rpow_le_rpow_of_exponent_le hω1.le (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one ω))
  simp only [one_pow, one_mul]
  rcases le_or_gt (ω ^ (1 / 4 : ℝ)) (ω / (2 * σ)) with hcase | hcase
  · have hprod := exists_dom_bound_lemma1_logRegVar_smallSigma hf hy₀ hω0 hσ hωq_ge hωy₀ hcase
      hbounds hb hωB
    have hpre : σ⁻¹ ^ m = σ ^ (-κ) := by
      rw [← Real.rpow_neg_one σ, ← Real.rpow_natCast (σ ^ (-1 : ℝ)) m, ← Real.rpow_mul hσ.le]
      congr 1; simp only [κ]; ring
    calc σ⁻¹ ^ m * ∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / f (2 * b i * ω)
        ≤ σ⁻¹ ^ m * K₁ := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = K₁ * σ ^ (-κ) := by rw [hpre, mul_comm]
      _ ≤ C₂ * (σ ^ (-κ) + 1) := by
          have hK₁ : K₁ ≤ C₂ := le_max_left _ _
          nlinarith [Real.rpow_pos_of_pos hσ (-κ)]
  · have hprod : σ⁻¹ ^ m * ∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / f (2 * b i * ω) ≤ K₂ :=
      exists_dom_bound_lemma1_logRegVar_largeSigma hf hfbdd hy₀ hω16 hωy₀ hσ hcase
        (hω₁ ω hωω₁) hbounds hO hb hωB
    have hK₂ : K₂ ≤ C₂ := le_max_right _ _
    have hC₂_nn : 0 ≤ C₂ := (lt_max_of_lt_left hK₁_pos).le
    calc σ⁻¹ ^ m * ∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / f (2 * b i * ω)
        ≤ C₂ := hprod.trans hK₂
      _ ≤ C₂ * (σ ^ (-κ) + 1) := by nlinarith [Real.rpow_pos_of_pos hσ (-κ)]

/-- Uniform-in-`σ` dominating bound for large `ω`: under `IsHeavyTailedErrorPDF f t` and
`t.SampleSizeCondition n O`, if `1 ≤ b i` for all `i ∈ O`, there exist constants `C₂ > 0`,
`κ > 0`, and `ω₀` independent of `ω` and `σ` such that for all `ω ≥ ω₀` and `σ > 0`,
`t.scaleFactor σ ^ |O| * σ⁻¹ ^ |Oᶜ| * ∏ i ∈ O, (σ⁻¹ * f(ω / (2 * σ))) / (t.scaleFactor σ *`
`f(2 * b i * ω)) ≤ C₂ * (σ ^ (-κ) + 1)`. -/
theorem exists_dom_bound_lemma1 {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {n : ℕ} {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O) {b : Fin n → ℝ}
    (hb : ∀ i ∈ O, 1 ≤ b i) :
    ∃ C₂ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ ω₀ : ℝ, ∀ ω ≥ ω₀, ∀ σ > 0,
      t.scaleFactor σ ^ O.card * σ⁻¹ ^ (Finset.univ \ O).card *
        (∏ i ∈ O, (σ⁻¹ * f (ω / (2 * σ))) / (t.scaleFactor σ * f (2 * b i * ω))) ≤
        C₂ * (σ ^ (-κ) + 1) := by
  cases t with
  | regularlyVarying _ _ =>
    simpa only [ErrorTailType.scaleFactor_regularlyVarying] using
      exists_dom_bound_lemma1_regVar hf (by simpa using hO) hb
  | logRegularlyVarying _ _ =>
    simpa only [ErrorTailType.scaleFactor_logRegularlyVarying] using
      exists_dom_bound_lemma1_logRegVar hf (by simpa using hO) hb

/-- Under `IsHeavyTailedErrorPDF f t` and `t.SampleSizeCondition n O` with `0 < n` and `1 ≤ b i`
for all `i ∈ O`, `(ω ^ n)⁻¹ * ∏ i ∈ O, (f (2 * b i * ω))⁻¹ → 0` as `ω → +∞`. -/
theorem tendsto_inv_pow_mul_prod_inv_errorPDF {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) {n : ℕ} {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O)
    (hn : 0 < n) {b : Fin n → ℝ} (hb : ∀ i ∈ O, 1 ≤ b i) :
    Tendsto (fun ω : ℝ ↦ (ω ^ n)⁻¹ * ∏ i ∈ O, (f (2 * b i * ω))⁻¹) atTop (𝓝 0) := by
  have hsum : (Finset.univ \ O).card + O.card = n := card_sdiff_add_card O
  have hnonneg : ∀ᶠ ω : ℝ in atTop,
      (0 : ℝ) ≤ (ω ^ n)⁻¹ * ∏ i ∈ O, (f (2 * b i * ω))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hω.le n))
      (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (hf.nonneg _))
  cases t with
  | regularlyVarying Cf α =>
    have hO_lt : α * (O.card : ℝ) < ((Finset.univ \ O).card : ℝ) := by simpa using hO
    set κ : ℝ := ((Finset.univ \ O).card : ℝ) - α * (O.card : ℝ)
    have hκ : 0 < κ := sub_pos.mpr hO_lt
    obtain ⟨y₀, _, hprod⟩ := prod_inv_errorPDF_regVar_le hf hb
    set K : ℝ := ∏ i ∈ O, (2 * Cf⁻¹ * (2 * b i) ^ (α + 1))
    have hlim : Tendsto (fun ω : ℝ ↦ K * ω ^ (-κ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hκ).const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg ?_
    filter_upwards [eventually_ge_atTop (max y₀ 1)] with ω hω
    have hω0 : 0 < ω := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hω)
    calc (ω ^ n)⁻¹ * ∏ i ∈ O, (f (2 * b i * ω))⁻¹
        ≤ (ω ^ n)⁻¹ * (K * ω ^ ((O.card : ℝ) * (α + 1))) := by gcongr; exact hprod ω hω
      _ = K * (ω ^ (-(n : ℝ)) * ω ^ ((O.card : ℝ) * (α + 1))) := by
          rw [← Real.rpow_natCast ω n, ← Real.rpow_neg hω0.le]; ring
      _ = K * ω ^ (-κ) := by
          rw [← Real.rpow_add hω0]; congr 2
          have hsumR : ((Finset.univ \ O).card : ℝ) + O.card = n := by exact_mod_cast hsum
          simp only [κ]; linarith
  | logRegularlyVarying Cf α =>
    have hO_le : O.card ≤ (Finset.univ \ O).card := by simpa using hO
    have hm_real : (0 : ℝ) < ((Finset.univ \ O).card : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨y₀, hy₀, hprod⟩ := prod_inv_errorPDF_logRegVar_le hf hb
    set K : ℝ := ∏ i ∈ O, (4 * Cf⁻¹ * b i * 2 ^ (α + 1))
    have hlim : Tendsto (fun ω : ℝ ↦ K * ((Real.log ω) ^ ((O.card : ℝ) * (α + 1)) /
        ω ^ ((Finset.univ \ O).card : ℝ))) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop ((O.card : ℝ) * (α + 1))
        hm_real).tendsto_div_nhds_zero.const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg ?_
    filter_upwards [eventually_ge_atTop (max y₀ (2 * (1 + ∑ i ∈ O, b i)))] with ω hω
    have hω0 : 0 < ω := lt_trans one_pos (lt_of_lt_of_le hy₀ (le_trans (le_max_left _ _) hω))
    have hpow : ω ^ n = ω ^ (Finset.univ \ O).card * ω ^ O.card := by rw [← pow_add, hsum]
    calc (ω ^ n)⁻¹ * ∏ i ∈ O, (f (2 * b i * ω))⁻¹
        ≤ (ω ^ n)⁻¹ * (K * ω ^ O.card * (Real.log ω) ^ ((O.card : ℝ) * (α + 1))) := by
          gcongr; exact hprod ω hω
      _ = K * ((Real.log ω) ^ ((O.card : ℝ) * (α + 1)) / ω ^ ((Finset.univ \ O).card : ℝ)) := by
          rw [hpow, Real.rpow_natCast]
          field_simp [(pow_ne_zero (Finset.univ \ O).card hω0.ne'),
            (pow_ne_zero O.card hω0.ne')]

/-- Polynomial growth of `∏ i ∈ O, (f (2 * b i * ω))⁻¹` is dominated by exponential decay
`exp (-c * ω)` for any `c > 0` (used for sub-exponential prior tails). -/
theorem tendsto_prod_inv_errorPDF_mul_exp_neg {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) {n : ℕ} {O : Finset (Fin n)} {b : Fin n → ℝ}
    (hb : ∀ i ∈ O, 1 ≤ b i) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ω : ℝ ↦ (∏ i ∈ O, (f (2 * b i * ω))⁻¹) * Real.exp (-c * ω)) atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ ω : ℝ in atTop,
      (0 : ℝ) ≤ (∏ i ∈ O, (f (2 * b i * ω))⁻¹) * Real.exp (-c * ω) :=
    Eventually.of_forall fun ω ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (hf.nonneg _)) (Real.exp_pos _).le
  have hexp_lim : ∀ (K r : ℝ), Tendsto (fun ω : ℝ ↦ K * ω ^ r * Real.exp (-c * ω)) atTop (𝓝 0) := by
    intro K r
    have h0 : Tendsto (fun ω : ℝ ↦ (K * c ^ (-r)) * ((c * ω) ^ r / Real.exp (c * ω)))
        atTop (𝓝 0) := by
      simpa using ((isLittleO_rpow_exp_atTop r).comp_tendsto
        (tendsto_id.const_mul_atTop hc)).tendsto_div_nhds_zero.const_mul (K * c ^ (-r))
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    rw [Real.mul_rpow hc.le hω.le, neg_mul, Real.exp_neg, Real.rpow_neg hc.le]
    field_simp [(Real.rpow_pos_of_pos hc r).ne', (Real.exp_pos (c * ω)).ne']
  cases t with
  | regularlyVarying Cf α =>
    obtain ⟨y₀, _, hprod⟩ := prod_inv_errorPDF_regVar_le hf hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hexp_lim (∏ i ∈ O, (2 * Cf⁻¹ * (2 * b i) ^ (α + 1))) ((O.card : ℝ) * (α + 1)))
      hnonneg ?_
    filter_upwards [eventually_ge_atTop (max y₀ 1)] with ω hω
    exact mul_le_mul_of_nonneg_right (hprod ω hω) (Real.exp_pos _).le
  | logRegularlyVarying Cf α =>
    obtain ⟨hCf, _, _, _⟩ := hf.tail
    obtain ⟨y₀, hy₀, hprod⟩ := prod_inv_errorPDF_logRegVar_le hf hb
    set K : ℝ := ∏ i ∈ O, (4 * Cf⁻¹ * b i * 2 ^ (α + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hexp_lim K ((O.card : ℝ) * (α + 2))) hnonneg ?_
    filter_upwards [eventually_ge_atTop (max y₀ (2 * (1 + ∑ i ∈ O, b i)))] with ω hω
    have hω1 : 1 < ω := lt_of_lt_of_le hy₀ (le_trans (le_max_left _ _) hω)
    have hω0 : 0 < ω := lt_trans one_pos hω1
    have hK_nn : 0 ≤ K := Finset.prod_nonneg fun i hi ↦ by
      have hbi : 1 ≤ b i := hb i hi; positivity
    have hrpow_le : (Real.log ω) ^ ((O.card : ℝ) * (α + 1)) ≤ ω ^ ((O.card : ℝ) * (α + 1)) :=
      Real.rpow_le_rpow (Real.log_pos hω1).le ((Real.log_le_sub_one_of_pos hω0).trans (by linarith))
        (by positivity)
    have hpow_comb : ω ^ O.card * ω ^ ((O.card : ℝ) * (α + 1)) =
        ω ^ ((O.card : ℝ) * (α + 2)) := by
      rw [← Real.rpow_natCast ω O.card, ← Real.rpow_add hω0]; congr 1; ring
    have hmain : ∏ i ∈ O, (f (2 * b i * ω))⁻¹ ≤ K * ω ^ ((O.card : ℝ) * (α + 2)) :=
      calc ∏ i ∈ O, (f (2 * b i * ω))⁻¹
          ≤ K * ω ^ O.card * (Real.log ω) ^ ((O.card : ℝ) * (α + 1)) := hprod ω hω
        _ ≤ K * ω ^ O.card * ω ^ ((O.card : ℝ) * (α + 1)) := by gcongr
        _ = K * (ω ^ O.card * ω ^ ((O.card : ℝ) * (α + 1))) := by ring
        _ = K * ω ^ ((O.card : ℝ) * (α + 2)) := by rw [hpow_comb]
    exact mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le

end Papers.arxiv_2501_06349
