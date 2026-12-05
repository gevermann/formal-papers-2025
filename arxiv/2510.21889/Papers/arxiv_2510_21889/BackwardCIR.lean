module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21889.CIRFramework

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Backward Causal Influence Range Definitions, Continuity Witness, and Bounds

Formalization of the backward (attributive) Causal Influence Range (CIR) framework: complete
backward maximum information deficit, $\varepsilon$-dependent subjective backward CIR length and
interval, objective backward CIR length and interval, explicit non-left-continuity Gaussian
posterior witness, interval inclusion properties, and Lebesgue-measure upper bound. Theorem 1,
near-zero maximum scale-invariance, and forward–backward time-reversal duality live in
`BackwardCIRApprox.lean`.

## Main declarations

* `Papers.arxiv_2510_21889.maxBackwardCir`, `Papers.arxiv_2510_21889.subjBackwardCirLen`,
  `Papers.arxiv_2510_21889.subjBackwardCirInterval`,
  `Papers.arxiv_2510_21889.objBackwardCirLen`,
  `Papers.arxiv_2510_21889.objBackwardCirInterval`,
  `Papers.arxiv_2510_21889.approxObjBackwardCirLen`,
  `Papers.arxiv_2510_21889.approxObjBackwardCirInterval`: backward CIR definitions.
* `Papers.arxiv_2510_21889.leftDiscontGaussianFamily`,
  `Papers.arxiv_2510_21889.not_continuousWithinAt_leftDiscontGaussianFamily`: genuine Gaussian
  posterior family demonstrating that `backwardCirMetric` need not be left-continuous at `T`.
* `Papers.arxiv_2510_21889.subjBackwardCirLen_le_mul_one_sub_meas`: Lebesgue-measure upper bound.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Section 2.3.4, Eqs. (15)–(19) & Remark
    `\label{rmk:continuity_back_CIR_metric}`.
  - Appendix C, Remarks
    `\label{rmk:backward_CIR_properties}` & `\label{rmk:subj_back_CIR_lebesgue}`.

## Formalization notes

None in this module (Theorem 1 equality characterization is treated in `BackwardCIRApprox.lean`
and `ErrataBackward.lean`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2510_21889

section BackwardCIR

variable {E : Type*} [MeasurableSpace E]

/-! ### 1. Definitions, Continuity Witness, and Endpoint Properties -/

/-- Maximum complete backward information deficit
$M^{\mathrm{b}}(T) := \sup_{\tau \in [0, 1]} \lim_{T' \to T^-} \delta^{\mathrm{b}}(\tau; T')$. -/
@[expose]
noncomputable def maxBackwardCir (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) : ℝ :=
  sSup (completeBackwardCirMetric P T '' Icc 0 1)

/-- Definitional unfolding of `maxBackwardCir`. -/
theorem maxBackwardCir_def (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) :
    maxBackwardCir P T = sSup (completeBackwardCirMetric P T '' Icc 0 1) :=
  rfl

/-- Pointwise upper bound `completeBackwardCirMetric P T τ ≤ maxBackwardCir P T` on `[0, 1]` when
bounded above. -/
theorem completeBackwardCirMetric_le_maxBackwardCir {P : ℝ → ℝ → ProbabilityMeasure E} {T τ : ℝ}
    (hbdd : BddAbove (completeBackwardCirMetric P T '' Icc 0 1)) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    completeBackwardCirMetric P T τ ≤ maxBackwardCir P T :=
  le_csSup hbdd (mem_image_of_mem _ hτ)

/-- Nonnegativity of `maxBackwardCir`. -/
theorem maxBackwardCir_nonneg (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) :
    0 ≤ maxBackwardCir P T := by
  by_cases hbdd : BddAbove (completeBackwardCirMetric P T '' Icc 0 1)
  · calc (0 : ℝ) = completeBackwardCirMetric P T 0 := (completeBackwardCirMetric_zero P T).symm
      _ ≤ maxBackwardCir P T :=
        completeBackwardCirMetric_le_maxBackwardCir hbdd ⟨le_rfl, zero_le_one⟩
  · rw [maxBackwardCir_def, Real.sSup_of_not_bddAbove hbdd]

/-- Positivity of `maxBackwardCir P T` ensures the image of `[0, 1]` is bounded above. -/
theorem bddAbove_of_maxBackwardCir_pos {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hM : 0 < maxBackwardCir P T) :
    BddAbove (completeBackwardCirMetric P T '' Icc 0 1) := by
  by_contra hnb
  rw [maxBackwardCir_def, Real.sSup_of_not_bddAbove hnb] at hM
  exact lt_irrefl 0 hM

/-- Right-endpoint formula at $\tau = 1$:
$\delta^{\mathrm{b}}(1; T') = |\delta(T', T') - \delta(0, T')| =
|\mathcal{P}(p_{T'}^{\mathrm{s}}, p_{T'}^{\mathrm{f}}) - \delta(0, T')|$. -/
theorem backwardCirMetric_one_eq (P : ℝ → ℝ → ProbabilityMeasure E) (T T' : ℝ) :
    backwardCirMetric P T T' 1 =
      |aciMetric (P T' T) (P T' T') - cirMetric P T 0 T'| := by
  simp [backwardCirMetric_def, cirMetric_diag_eq_aciMetric]

/-- Subjective backward CIR length
$\tilde{\tau}^{\mathrm{b}}(T, \varepsilon) :=
T (1 - \sup\{\tau \in [0, 1] : \lim_{T' \to T^-} \delta^{\mathrm{b}}(\tau; T') \le \varepsilon\})$,
with value `0` when $\varepsilon < 0$. -/
@[expose]
noncomputable def subjBackwardCirLen (P : ℝ → ℝ → ProbabilityMeasure E) (T ε : ℝ) : ℝ :=
  if ε < 0 then 0
  else T * (1 - sSup {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε})

/-- Definitional unfolding of `subjBackwardCirLen`. -/
theorem subjBackwardCirLen_def (P : ℝ → ℝ → ProbabilityMeasure E) (T ε : ℝ) :
    subjBackwardCirLen P T ε =
      if ε < 0 then 0
      else T * (1 - sSup {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}) :=
  rfl

/-- Subjective backward CIR interval
$\widetilde{\mathrm{CIR}}^{\mathrm{b}}(T, \varepsilon) :=
[T - \tilde{\tau}^{\mathrm{b}}(T, \varepsilon), T]$. -/
@[expose]
noncomputable def subjBackwardCirInterval (P : ℝ → ℝ → ProbabilityMeasure E) (T ε : ℝ) : Set ℝ :=
  Icc (T - subjBackwardCirLen P T ε) T

/-- Objective backward CIR length
$\tau^{\mathrm{b}}(T) := \frac{1}{M^{\mathrm{b}}(T)}
\int_0^{M^{\mathrm{b}}(T)} \tilde{\tau}^{\mathrm{b}}(T, \varepsilon)\,d\varepsilon$. -/
@[expose]
noncomputable def objBackwardCirLen (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) : ℝ :=
  (maxBackwardCir P T)⁻¹ * ∫ ε in (0 : ℝ)..maxBackwardCir P T, subjBackwardCirLen P T ε

/-- Definitional unfolding of `objBackwardCirLen`. -/
theorem objBackwardCirLen_def (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) :
    objBackwardCirLen P T =
      (maxBackwardCir P T)⁻¹ * ∫ ε in (0 : ℝ)..maxBackwardCir P T, subjBackwardCirLen P T ε :=
  rfl

/-- Objective backward CIR interval
$\mathrm{CIR}^{\mathrm{b}}(T) := [T - \tau^{\mathrm{b}}(T), T]$. -/
@[expose]
noncomputable def objBackwardCirInterval (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) : Set ℝ :=
  Icc (T - objBackwardCirLen P T) T

/-- Computationally efficient upper-bound approximation of the objective backward CIR length:
$\tau^{\mathrm{b}}_{\mathrm{approx}}(T) := \frac{T}{M^{\mathrm{b}}(T)}
\int_0^1 \lim_{T' \to T^-} \delta^{\mathrm{b}}(\tau; T')\,d\tau$. -/
@[expose]
noncomputable def approxObjBackwardCirLen (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) : ℝ :=
  (T / maxBackwardCir P T) * ∫ τ in (0 : ℝ)..1, completeBackwardCirMetric P T τ

/-- Definitional unfolding of `approxObjBackwardCirLen`. -/
theorem approxObjBackwardCirLen_def (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) :
    approxObjBackwardCirLen P T =
      (T / maxBackwardCir P T) * ∫ τ in (0 : ℝ)..1, completeBackwardCirMetric P T τ :=
  rfl

/-- Approximate objective backward CIR interval
$[T - \tau^{\mathrm{b}}_{\mathrm{approx}}(T), T]$. -/
@[expose]
noncomputable def approxObjBackwardCirInterval (P : ℝ → ℝ → ProbabilityMeasure E)
    (T : ℝ) : Set ℝ :=
  Icc (T - approxObjBackwardCirLen P T) T

/-- Explicit Gaussian posterior family `N(t, 1)` for `T' < 1` and `N(0, 1)` for `1 ≤ T'`,
demonstrating failure of left-continuity of `T' ↦ backwardCirMetric P 1 T' τ` at `T' = 1`. -/
noncomputable def leftDiscontGaussianFamily (t T' : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal (if T' < 1 then t else 0) 1).toProbabilityMeasure

/-- At `T' = 1`, `backwardCirMetric leftDiscontGaussianFamily 1 1 τ = 0`. -/
theorem backwardCirMetric_leftDiscontGaussianFamily_one (τ : ℝ) :
    backwardCirMetric leftDiscontGaussianFamily 1 1 τ = 0 :=
  backwardCirMetric_self leftDiscontGaussianFamily 1 τ

/-- Exact formula for `backwardCirMetric leftDiscontGaussianFamily 1 T' τ` when `T' < 1`. -/
theorem backwardCirMetric_leftDiscontGaussianFamily_lt {T' τ : ℝ} (hT' : T' < 1) :
    backwardCirMetric leftDiscontGaussianFamily 1 T' τ = (τ * T') ^ 2 / 2 := by
  have hkl : ∀ t, cirMetric leftDiscontGaussianFamily 1 t T' = t ^ 2 / 2 := by
    intro t
    have h1_meas : leftDiscontGaussianFamily t 1 = (gaussianReal 0 1).toProbabilityMeasure :=
      Subtype.ext (by simp [leftDiscontGaussianFamily])
    have hT'_meas : leftDiscontGaussianFamily t T' = (gaussianReal t 1).toProbabilityMeasure :=
      Subtype.ext (by simp [leftDiscontGaussianFamily, hT'])
    rw [cirMetric_def, aciMetric_def, aciDivergence_def, h1_meas, hT'_meas]
    rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
    rw [toReal_klDiv_gaussianReal_same_var (0 : ℝ) t (v := 1) one_ne_zero]
    norm_num
  rw [backwardCirMetric_def, hkl (τ * T'), hkl 0]
  have hsq : 0 ≤ (τ * T') ^ 2 / 2 := by positivity
  simpa using abs_of_nonneg hsq

private lemma tendsto_leftDiscontGaussianFamily (τ : ℝ) :
    Tendsto (fun T' ↦ backwardCirMetric leftDiscontGaussianFamily 1 T' τ)
      (𝓝[<] (1 : ℝ)) (𝓝 (τ ^ 2 / 2)) := by
  have hev : ∀ᶠ T' in 𝓝[<] (1 : ℝ),
      backwardCirMetric leftDiscontGaussianFamily 1 T' τ = (τ * T') ^ 2 / 2 := by
    filter_upwards [self_mem_nhdsWithin] with T' hT'
    exact backwardCirMetric_leftDiscontGaussianFamily_lt hT'
  have hc : Continuous (fun T' : ℝ ↦ (τ * T') ^ 2 / 2) := by fun_prop
  have htend : Tendsto (fun T' : ℝ ↦ (τ * T') ^ 2 / 2) (𝓝[<] (1 : ℝ)) (𝓝 (τ ^ 2 / 2)) := by
    simpa [mul_one] using
      (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  exact htend.congr' (EventuallyEq.symm hev)

/-- Limiting complete backward CIR metric `completeBackwardCirMetric leftDiscontGaussianFamily 1 τ
= τ ^ 2 / 2`. -/
theorem completeBackwardCirMetric_leftDiscontGaussianFamily (τ : ℝ) :
    completeBackwardCirMetric leftDiscontGaussianFamily 1 τ = τ ^ 2 / 2 :=
  completeBackwardCirMetric_eq_of_tendsto (tendsto_leftDiscontGaussianFamily τ)

/-- Even though `backwardCirMetric P T T τ = 0`, the left limit `completeBackwardCirMetric P T τ`
can be nonzero for `τ ≠ 0`, so `T' ↦ backwardCirMetric P T T' τ` is not necessarily
left-continuous at `T`. -/
theorem not_continuousWithinAt_leftDiscontGaussianFamily {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ ContinuousWithinAt (fun T' ↦ backwardCirMetric leftDiscontGaussianFamily 1 T' τ)
      (Iio 1) 1 := by
  intro hcont
  have h1 : Tendsto (fun T' ↦ backwardCirMetric leftDiscontGaussianFamily 1 T' τ)
      (𝓝[<] (1 : ℝ)) (𝓝 (backwardCirMetric leftDiscontGaussianFamily 1 1 τ)) := hcont
  have h2 := tendsto_leftDiscontGaussianFamily τ
  have heq := tendsto_nhds_unique h2 h1
  rw [backwardCirMetric_leftDiscontGaussianFamily_one] at heq
  have hsq : τ ^ 2 = 0 := by linarith
  exact hτ (sq_eq_zero_iff.mp hsq)

/-! ### 2. Subjective and Objective Backward CIR Bounds and Inclusion Properties -/

/-- For negative thresholds $\varepsilon < 0$, the subjective backward CIR length vanishes. -/
theorem subjBackwardCirLen_zero_of_neg {P : ℝ → ℝ → ProbabilityMeasure E} {T ε : ℝ}
    (hε : ε < 0) :
    subjBackwardCirLen P T ε = 0 :=
  ite_eq_left hε

private lemma zero_mem_sublevel (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (0 : ℝ) ∈ {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε} := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [completeBackwardCirMetric_zero]
  exact hε

/-- For thresholds $\varepsilon \ge M^{\mathrm{b}}(T)$, the subjective backward CIR length
vanishes. -/
theorem subjBackwardCirLen_zero_of_le {P : ℝ → ℝ → ProbabilityMeasure E} {T ε : ℝ}
    (hbdd : BddAbove (completeBackwardCirMetric P T '' Icc 0 1))
    (hε : maxBackwardCir P T ≤ ε) :
    subjBackwardCirLen P T ε = 0 := by
  have hε0 : 0 ≤ ε := (maxBackwardCir_nonneg P T).trans hε
  rw [subjBackwardCirLen_def, ite_eq_right (not_lt.mpr hε0)]
  set S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}
  have h1S : (1 : ℝ) ∈ S :=
    ⟨⟨zero_le_one, le_rfl⟩,
      (completeBackwardCirMetric_le_maxBackwardCir hbdd ⟨zero_le_one, le_rfl⟩).trans hε⟩
  have hs_le : sSup S ≤ 1 := csSup_le ⟨1, h1S⟩ fun τ hτ ↦ hτ.1.2
  have h1_le : 1 ≤ sSup S := le_csSup ⟨1, fun τ hτ ↦ hτ.1.2⟩ h1S
  have hs1 : sSup S = 1 := le_antisymm hs_le h1_le
  rw [hs1, sub_self, mul_zero]

/-- Nonnegativity of `subjBackwardCirLen` whenever `0 ≤ T`. -/
theorem subjBackwardCirLen_nonneg {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (ε : ℝ) :
    0 ≤ subjBackwardCirLen P T ε := by
  rw [subjBackwardCirLen_def]
  split_ifs with h
  · exact le_rfl
  · have hε : 0 ≤ ε := not_lt.mp h
    have hs1 : sSup {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε} ≤ 1 :=
      csSup_le ⟨0, zero_mem_sublevel P T hε⟩ fun τ hτ ↦ hτ.1.2
    exact mul_nonneg hT (sub_nonneg.mpr hs1)

/-- Upper bound `subjBackwardCirLen P T ε ≤ T` whenever `0 ≤ T`. -/
theorem subjBackwardCirLen_le {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (ε : ℝ) :
    subjBackwardCirLen P T ε ≤ T := by
  rw [subjBackwardCirLen_def]
  split_ifs with h
  · exact hT
  · have hs0 : 0 ≤ sSup {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε} :=
      Real.sSup_nonneg fun τ ⟨hτI, _⟩ ↦ hτI.1
    nlinarith

/-- The subjective backward CIR interval lies inside `[0, T]` whenever `0 ≤ T`. -/
theorem subjBackwardCirInterval_subset_Icc {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (ε : ℝ) :
    subjBackwardCirInterval P T ε ⊆ Icc 0 T := by
  intro x hx
  exact ⟨by linarith [subjBackwardCirLen_le (P := P) hT ε, hx.1], hx.2⟩

/-- On `[0, ∞)`, `subjBackwardCirLen P T` is antitone (nonincreasing) in the threshold
$\varepsilon$. -/
theorem subjBackwardCirLen_antitoneOn (P : ℝ → ℝ → ProbabilityMeasure E) {T : ℝ}
    (hT : 0 ≤ T) :
    AntitoneOn (subjBackwardCirLen P T) (Ici 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hε
  have h1 : ¬ ε₁ < 0 := not_lt.mpr hε₁
  have h2 : ¬ ε₂ < 0 := not_lt.mpr hε₂
  rw [subjBackwardCirLen_def, ite_eq_right h2, subjBackwardCirLen_def, ite_eq_right h1]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hT
  refine csSup_le_csSup ⟨1, fun τ hτ ↦ hτ.1.2⟩ ⟨0, zero_mem_sublevel P T hε₁⟩ ?_
  intro τ hτ
  exact ⟨hτ.1, hτ.2.trans hε⟩

/-- Interval integrability of `ε ↦ subjBackwardCirLen P T ε` over `[0, M^b(T)]`. -/
theorem intervalIntegrable_subjBackwardCirLen (P : ℝ → ℝ → ProbabilityMeasure E) {T : ℝ}
    (hT : 0 ≤ T) :
    IntervalIntegrable (subjBackwardCirLen P T) volume 0 (maxBackwardCir P T) := by
  have hM : 0 ≤ maxBackwardCir P T := maxBackwardCir_nonneg P T
  refine ((subjBackwardCirLen_antitoneOn P hT).mono ?_).intervalIntegrable
  rw [uIcc_of_le hM]
  exact fun ε hε ↦ hε.1

/-- For `0 ≤ ε`, the subjective backward CIR length satisfies
$$\tilde{\tau}^{\mathrm{b}}(T, \varepsilon) \le
T \Big(1 - \lambda_{\mathrm{I}}\Big(\Big\{\tau \in \mathrm{I} :
  \lim_{T' \to T^-} \delta^{\mathrm{b}}(\tau; T') \le \varepsilon\Big\}\Big)\Big).$$ -/
theorem subjBackwardCirLen_le_mul_one_sub_meas {P : ℝ → ℝ → ProbabilityMeasure E} {T ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    subjBackwardCirLen P T ε ≤
      T * (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}) := by
  set S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}
  have hS_ne : S.Nonempty := ⟨0, zero_mem_sublevel P T hε⟩
  set s := sSup S
  have hs0 : 0 ≤ s := Real.sSup_nonneg fun τ ⟨hτI, _⟩ ↦ hτI.1
  have hsub : S ⊆ Icc (0 : ℝ) s := fun τ hτ ↦ ⟨hτ.1.1, le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hτ⟩
  have hvol : volume.real S ≤ s := by
    calc volume.real S ≤ volume.real (Icc (0 : ℝ) s) :=
          ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub)
      _ = s := by rw [Real.volume_real_Icc, sub_zero, max_eq_left hs0]
  rw [subjBackwardCirLen_def, ite_eq_right (not_lt.mpr hε)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hvol 1) hT

/-- Nonnegativity of `objBackwardCirLen` whenever `0 ≤ T`. -/
theorem objBackwardCirLen_nonneg {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) :
    0 ≤ objBackwardCirLen P T := by
  have hM := maxBackwardCir_nonneg P T
  rw [objBackwardCirLen_def]
  refine mul_nonneg (inv_nonneg.mpr hM) ?_
  exact intervalIntegral.integral_nonneg hM fun ε _ ↦ subjBackwardCirLen_nonneg hT ε

/-- Upper bound `objBackwardCirLen P T ≤ T` whenever `0 ≤ T` and `0 < maxBackwardCir P T`. -/
theorem objBackwardCirLen_le {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (hM : 0 < maxBackwardCir P T) :
    objBackwardCirLen P T ≤ T := by
  rw [objBackwardCirLen_def]
  have hint : ∫ ε in (0 : ℝ)..maxBackwardCir P T, subjBackwardCirLen P T ε ≤
      ∫ _ in (0 : ℝ)..maxBackwardCir P T, T := by
    refine intervalIntegral.integral_mono_on hM.le (intervalIntegrable_subjBackwardCirLen P hT)
      intervalIntegrable_const fun ε _ ↦ subjBackwardCirLen_le hT ε
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  calc (maxBackwardCir P T)⁻¹ * ∫ ε in (0 : ℝ)..maxBackwardCir P T, subjBackwardCirLen P T ε
      ≤ (maxBackwardCir P T)⁻¹ * (maxBackwardCir P T * T) :=
        mul_le_mul_of_nonneg_left hint (inv_pos.mpr hM).le
    _ = T := by field_simp [hM.ne']

/-- The objective backward CIR interval lies inside `[0, T]` whenever `0 ≤ T` and
`0 < maxBackwardCir P T`. -/
theorem objBackwardCirInterval_subset_Icc {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (hM : 0 < maxBackwardCir P T) :
    objBackwardCirInterval P T ⊆ Icc 0 T := by
  intro x hx
  exact ⟨by linarith [objBackwardCirLen_le (P := P) hT hM, hx.1], hx.2⟩

/-- The objective backward CIR interval contains the minimal subjective interval (at
$\varepsilon = M^{\mathrm{b}}(T)$). -/
theorem minimal_subj_subset_objBackwardCirInterval {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (hbdd : BddAbove (completeBackwardCirMetric P T '' Icc 0 1)) :
    subjBackwardCirInterval P T (maxBackwardCir P T) ⊆ objBackwardCirInterval P T := by
  intro x hx
  rw [subjBackwardCirInterval, subjBackwardCirLen_zero_of_le hbdd le_rfl, sub_zero] at hx
  exact ⟨by linarith [objBackwardCirLen_nonneg (P := P) hT, hx.1], hx.2⟩

/-- The objective backward CIR interval is contained in the maximal subjective interval (at
$\varepsilon = 0$). -/
theorem objBackwardCirInterval_subset_maximal_subj {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (hM : 0 < maxBackwardCir P T) :
    objBackwardCirInterval P T ⊆ subjBackwardCirInterval P T 0 := by
  intro x hx
  have hle : objBackwardCirLen P T ≤ subjBackwardCirLen P T 0 := by
    rw [objBackwardCirLen_def]
    have hint : ∫ ε in (0 : ℝ)..maxBackwardCir P T, subjBackwardCirLen P T ε ≤
        ∫ _ in (0 : ℝ)..maxBackwardCir P T, subjBackwardCirLen P T 0 := by
      refine intervalIntegral.integral_mono_on hM.le (intervalIntegrable_subjBackwardCirLen P hT)
        intervalIntegrable_const fun ε hε ↦ subjBackwardCirLen_antitoneOn P hT le_rfl hε.1 hε.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc (maxBackwardCir P T)⁻¹ * ∫ ε in (0 : ℝ)..maxBackwardCir P T, subjBackwardCirLen P T ε
        ≤ (maxBackwardCir P T)⁻¹ * (maxBackwardCir P T * subjBackwardCirLen P T 0) :=
          mul_le_mul_of_nonneg_left hint (inv_pos.mpr hM).le
      _ = subjBackwardCirLen P T 0 := by field_simp [hM.ne']
  exact ⟨by linarith [hx.1], hx.2⟩

end BackwardCIR

end Papers.arxiv_2510_21889
