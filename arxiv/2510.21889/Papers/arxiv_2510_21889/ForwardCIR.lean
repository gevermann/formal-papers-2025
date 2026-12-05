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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Forward Causal Influence Range Theory and Lower-Bound Approximation

Formalization of the forward (predictive) Causal Influence Range (CIR) framework: maximum
forward information deficit, $\varepsilon$-dependent subjective forward CIR length and interval,
threshold-free objective forward CIR length and interval, Lebesgue-measure overestimate bound,
near-zero maximum scale-invariance behavior, and the computationally efficient time-integral
lower-bound approximation with equality characterization.

## Main declarations

* `Papers.arxiv_2510_21889.maxForwardCir`, `Papers.arxiv_2510_21889.subjForwardCirLen`,
  `Papers.arxiv_2510_21889.subjForwardCirInterval`,
  `Papers.arxiv_2510_21889.objForwardCirLen`,
  `Papers.arxiv_2510_21889.objForwardCirInterval`,
  `Papers.arxiv_2510_21889.approxObjForwardCirLen`,
  `Papers.arxiv_2510_21889.approxObjForwardCirInterval`: forward CIR definitions.
* `Papers.arxiv_2510_21889.forwardCirMetric_zero_eq_aciMetric`,
  `Papers.arxiv_2510_21889.forwardCirMetric_one_eq_zero`,
  `Papers.arxiv_2510_21889.maxForwardCir_eq_zero_of_eq`: endpoint identities.
* `Papers.arxiv_2510_21889.subjForwardCirLen_ge_mul_meas`: subjective forward CIR Lebesgue
  overestimate bound.
* `Papers.arxiv_2510_21889.approxObjForwardCirLen_eq_integral_cirMetric`,
  `Papers.arxiv_2510_21889.approxObjForwardCirLen_le_objForwardCirLen`,
  `Papers.arxiv_2510_21889.approxObjForwardCirLen_eq_objForwardCirLen_of_antitoneOn`,
  `Papers.arxiv_2510_21889.approxObjForwardCirLen_eq_objForwardCirLen_iff_antitoneOn`:
  computationally efficient lower-bound approximation and exactness characterization.
* `Papers.arxiv_2510_21889.smallAciForwardGaussianFamily`,
  `Papers.arxiv_2510_21889.smallAciForwardGaussianFamily_inflation`: Gaussian posterior witness
  showing scale-invariant objective forward CIR length $(T - t) / 2$ at arbitrarily small positive
  maximum information deficit $M^{\mathrm{f}}(t) = \eta < \zeta$.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Section 2.3.2, Eqs. (7)–(11): `maxForwardCir`,
    `subjForwardCirLen`, `subjForwardCirInterval`, `objForwardCirLen`, `objForwardCirInterval`,
    and maximal/minimal subjective interval sandwich.
  - Section 2.3.3, Eq. (12) &
    `\label{rmk:approx_obj_forw_CIR_interval}`: `approxObjForwardCirLen`,
    `approxObjForwardCirInterval`, `approxObjForwardCirLen_le_objForwardCirLen`, and
    monotonicity equality condition.
  - Appendix B, & `\label{rmk:caveat_forw_CIR}`: endpoint properties,
    Lebesgue lower bound, and near-zero maximum inflation behavior.

## Formalization notes

* Section 2.3.3 (`main.tex:379-382`) asserts that equality in Eq. (12) holds if and only if
  $\delta^{\mathrm{f}}(\cdot; t)$ is nonincreasing on $[0, 1]$, in which case
  $M^{\mathrm{f}}(t) = \delta^{\mathrm{f}}(0; t) = \delta(t, t)$. Under lower semicontinuity or
  measurability alone, equality holds whenever the
  function is nonincreasing, whereas the converse requires upper semicontinuity (e.g., continuity)
  as proved in `approxObjForwardCirLen_eq_objForwardCirLen_iff_antitoneOn` (see
  `ErrataForward.lean` for a weakly continuous bounded-density counterexample where equality in
  Eq. (12) holds while both `AntitoneOn` and $M^{\mathrm{f}}(t) = \delta^{\mathrm{f}}(0; t)$ fail).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2510_21889

section ForwardCIR

variable {E : Type*} [MeasurableSpace E]

/-! ### 1. Definitions and Basic Endpoint Properties -/

/-- Maximum forward information deficit $M^{\mathrm{f}}(t) := \sup_{\tau \in [0, 1]}
\delta^{\mathrm{f}}(\tau; t)$. -/
@[expose]
noncomputable def maxForwardCir (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) : ℝ :=
  sSup (forwardCirMetric P T t '' Icc 0 1)

/-- Definitional unfolding of `maxForwardCir`. -/
theorem maxForwardCir_def (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) :
    maxForwardCir P T t = sSup (forwardCirMetric P T t '' Icc 0 1) :=
  rfl

/-- At `t = T`, `forwardCirMetric P T T τ = 0` identically, so `maxForwardCir P T T = 0`. -/
@[simp]
theorem forwardCirMetric_at_horizon (P : ℝ → ℝ → ProbabilityMeasure E) (T τ : ℝ) :
    forwardCirMetric P T T τ = 0 := by
  simp [forwardCirMetric_def]

/-- At `t = T`, the maximum forward information deficit vanishes (`M^f(T) = 0`), so any hypothesis
`0 < maxForwardCir P T t` with `t ≤ T` necessarily forces `t < T`. -/
theorem maxForwardCir_eq_zero_of_eq (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) :
    maxForwardCir P T T = 0 := by
  rw [maxForwardCir_def]
  have himg : forwardCirMetric P T T '' Icc (0 : ℝ) 1 = {0} := by
    ext y
    simp only [mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨τ, _, rfl⟩
      exact forwardCirMetric_at_horizon P T τ
    · rintro rfl
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, forwardCirMetric_at_horizon P T 0⟩
  rw [himg, csSup_singleton]

/-- Strict positivity of `maxForwardCir P T t` with `t ≤ T` implies `t < T`. -/
theorem lt_of_le_of_maxForwardCir_pos {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hM : 0 < maxForwardCir P T t) : t < T := by
  refine lt_of_le_of_ne htT ?_
  rintro rfl
  rw [maxForwardCir_eq_zero_of_eq] at hM
  exact lt_irrefl 0 hM

/-- At $\tau = 0$, the forward CIR metric equals the ACI metric at time $t$. -/
theorem forwardCirMetric_zero_eq_aciMetric (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) :
    forwardCirMetric P T t 0 = aciMetric (P t T) (P t t) := by
  simp [forwardCirMetric_def, cirMetric_def]

/-- At $\tau = 1$, the forward CIR metric vanishes: $\delta^{\mathrm{f}}(1; t) = 0$. -/
@[simp]
theorem forwardCirMetric_one_eq_zero (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) :
    forwardCirMetric P T t 1 = 0 := by
  simp [forwardCirMetric_def]

/-- Pointwise upper bound `forwardCirMetric P T t τ ≤ maxForwardCir P T t` on `[0, 1]` when
bounded above. -/
theorem forwardCirMetric_le_maxForwardCir {P : ℝ → ℝ → ProbabilityMeasure E} {T t τ : ℝ}
    (hbdd : BddAbove (forwardCirMetric P T t '' Icc 0 1)) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    forwardCirMetric P T t τ ≤ maxForwardCir P T t :=
  le_csSup hbdd (mem_image_of_mem _ hτ)

/-- Nonnegativity of `maxForwardCir`. -/
theorem maxForwardCir_nonneg (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) :
    0 ≤ maxForwardCir P T t := by
  by_cases hbdd : BddAbove (forwardCirMetric P T t '' Icc 0 1)
  · exact (forwardCirMetric_nonneg P T t 0).trans
      (forwardCirMetric_le_maxForwardCir hbdd ⟨le_rfl, zero_le_one⟩)
  · rw [maxForwardCir_def, Real.sSup_of_not_bddAbove hbdd]

/-- Positivity of `maxForwardCir P T t` ensures the image of `[0, 1]` is bounded above. -/
theorem bddAbove_of_maxForwardCir_pos {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (hM : 0 < maxForwardCir P T t) :
    BddAbove (forwardCirMetric P T t '' Icc 0 1) := by
  by_contra hnb
  rw [maxForwardCir_def, Real.sSup_of_not_bddAbove hnb] at hM
  exact lt_irrefl 0 hM

/-- Subjective forward CIR length $\tilde{\tau}^{\mathrm{f}}(t, \varepsilon) := (T - t)
\sup\{\tau \in [0, 1] : \delta^{\mathrm{f}}(\tau; t) > \varepsilon\}$ (with value `0` when
$\varepsilon \ge M^{\mathrm{f}}(t)$). -/
@[expose]
noncomputable def subjForwardCirLen (P : ℝ → ℝ → ProbabilityMeasure E) (T t ε : ℝ) : ℝ :=
  if maxForwardCir P T t ≤ ε then 0
  else (T - t) * sSup {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ}

/-- Definitional unfolding of `subjForwardCirLen`. -/
theorem subjForwardCirLen_def (P : ℝ → ℝ → ProbabilityMeasure E) (T t ε : ℝ) :
    subjForwardCirLen P T t ε =
      if maxForwardCir P T t ≤ ε then 0
      else (T - t) * sSup {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ} :=
  rfl

/-- Subjective forward CIR interval $\widetilde{\mathrm{CIR}}^{\mathrm{f}}(t, \varepsilon) :=
[t, t + \tilde{\tau}^{\mathrm{f}}(t, \varepsilon)]$. -/
@[expose]
noncomputable def subjForwardCirInterval (P : ℝ → ℝ → ProbabilityMeasure E)
    (T t ε : ℝ) : Set ℝ :=
  Icc t (t + subjForwardCirLen P T t ε)

/-- Objective forward CIR length $\tau^{\mathrm{f}}(t) := \frac{1}{M^{\mathrm{f}}(t)}
\int_0^{M^{\mathrm{f}}(t)} \tilde{\tau}^{\mathrm{f}}(t, \varepsilon)\,d\varepsilon$. -/
@[expose]
noncomputable def objForwardCirLen (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) : ℝ :=
  (maxForwardCir P T t)⁻¹ * ∫ ε in (0 : ℝ)..maxForwardCir P T t, subjForwardCirLen P T t ε

/-- Definitional unfolding of `objForwardCirLen`. -/
theorem objForwardCirLen_def (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) :
    objForwardCirLen P T t =
      (maxForwardCir P T t)⁻¹ * ∫ ε in (0 : ℝ)..maxForwardCir P T t, subjForwardCirLen P T t ε :=
  rfl

/-- Objective forward CIR interval $\mathrm{CIR}^{\mathrm{f}}(t) :=
[t, t + \tau^{\mathrm{f}}(t)]$. -/
@[expose]
noncomputable def objForwardCirInterval (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) : Set ℝ :=
  Icc t (t + objForwardCirLen P T t)

/-- Computationally efficient lower-bound approximation of the objective forward CIR length:
$\tau^{\mathrm{f}}_{\mathrm{approx}}(t) := \frac{T - t}{M^{\mathrm{f}}(t)} \int_0^1
\delta^{\mathrm{f}}(\tau; t)\,d\tau$. -/
@[expose]
noncomputable def approxObjForwardCirLen (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) : ℝ :=
  ((T - t) / maxForwardCir P T t) * ∫ τ in (0 : ℝ)..1, forwardCirMetric P T t τ

/-- Definitional unfolding of `approxObjForwardCirLen`. -/
theorem approxObjForwardCirLen_def (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) :
    approxObjForwardCirLen P T t =
      ((T - t) / maxForwardCir P T t) * ∫ τ in (0 : ℝ)..1, forwardCirMetric P T t τ :=
  rfl

/-- Approximate objective forward CIR interval $[t, t + \tau^{\mathrm{f}}_{\mathrm{approx}}(t)]$. -/
@[expose]
noncomputable def approxObjForwardCirInterval (P : ℝ → ℝ → ProbabilityMeasure E)
    (T t : ℝ) : Set ℝ :=
  Icc t (t + approxObjForwardCirLen P T t)

/-! ### 2. Subjective and Objective Forward CIR Bounds and Inclusion Properties -/

/-- For thresholds $\varepsilon \ge M^{\mathrm{f}}(t)$, the subjective forward CIR length vanishes.
-/
theorem subjForwardCirLen_zero_of_le {P : ℝ → ℝ → ProbabilityMeasure E} {T t ε : ℝ}
    (hε : maxForwardCir P T t ≤ ε) :
    subjForwardCirLen P T t ε = 0 :=
  ite_eq_left hε

/-- Nonnegativity of `subjForwardCirLen` whenever `t ≤ T`. -/
theorem subjForwardCirLen_nonneg {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (ε : ℝ) :
    0 ≤ subjForwardCirLen P T t ε := by
  rw [subjForwardCirLen_def]
  split_ifs with h
  · exact le_rfl
  · refine mul_nonneg (sub_nonneg.mpr htT) ?_
    exact Real.sSup_nonneg fun τ ⟨hτI, _⟩ ↦ hτI.1

/-- Upper bound `subjForwardCirLen P T t ε ≤ T - t` whenever `t ≤ T`. -/
theorem subjForwardCirLen_le {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (ε : ℝ) :
    subjForwardCirLen P T t ε ≤ T - t := by
  rw [subjForwardCirLen_def]
  split_ifs with h
  · exact sub_nonneg.mpr htT
  · by_cases hne : {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ}.Nonempty
    · have hs : sSup {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ} ≤ 1 :=
        csSup_le hne fun τ hτ ↦ hτ.1.2
      nlinarith [sub_nonneg.mpr htT]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, mul_zero]
      exact sub_nonneg.mpr htT

/-- The subjective forward CIR interval lies inside `[t, T]` whenever `t ≤ T`. -/
theorem subjForwardCirInterval_subset_Icc {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (ε : ℝ) :
    subjForwardCirInterval P T t ε ⊆ Icc t T := by
  intro x hx
  exact ⟨hx.1, hx.2.trans (by linarith [subjForwardCirLen_le (P := P) htT ε])⟩

/-- The subjective forward CIR length is antitone (nonincreasing) in the threshold $\varepsilon$.
-/
theorem subjForwardCirLen_antitone (P : ℝ → ℝ → ProbabilityMeasure E) {T t : ℝ}
    (htT : t ≤ T) :
    Antitone (subjForwardCirLen P T t) := by
  intro ε₁ ε₂ hε
  rw [subjForwardCirLen_def, subjForwardCirLen_def]
  by_cases h₂ : maxForwardCir P T t ≤ ε₂ <;> by_cases h₁ : maxForwardCir P T t ≤ ε₁
  · simp [h₁, h₂]
  · simp only [h₁, h₂, ↓reduceIte]
    exact mul_nonneg (sub_nonneg.mpr htT) (Real.sSup_nonneg fun τ ⟨hτI, _⟩ ↦ hτI.1)
  · exfalso; exact h₂ (h₁.trans hε)
  · simp only [h₁, h₂, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr htT)
    by_cases hne₂ : {τ ∈ Icc (0 : ℝ) 1 | ε₂ < forwardCirMetric P T t τ}.Nonempty
    · refine csSup_le_csSup ⟨(1 : ℝ), fun τ hτ ↦ hτ.1.2⟩ hne₂ fun τ hτ ↦ ?_
      exact ⟨hτ.1, lt_of_le_of_lt hε hτ.2⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne₂, Real.sSup_empty]
      exact Real.sSup_nonneg fun τ ⟨hτI, _⟩ ↦ hτI.1

/-- Interval integrability of `ε ↦ subjForwardCirLen P T t ε` over `[0, M^f(t)]` by antitonicity.
-/
theorem intervalIntegrable_subjForwardCirLen (P : ℝ → ℝ → ProbabilityMeasure E) {T t : ℝ}
    (htT : t ≤ T) :
    IntervalIntegrable (subjForwardCirLen P T t) volume 0 (maxForwardCir P T t) :=
  (subjForwardCirLen_antitone P htT).intervalIntegrable

/-- The subjective forward CIR length dominates
$$(T - t) \lambda_{\mathrm{I}}(\{\tau \in \mathrm{I} :
  \delta^{\mathrm{f}}(\tau; t) > \varepsilon\}).$$ -/
theorem subjForwardCirLen_ge_mul_meas {P : ℝ → ℝ → ProbabilityMeasure E} {T t ε : ℝ}
    (htT : t ≤ T) (hbdd : BddAbove (forwardCirMetric P T t '' Icc 0 1)) :
    (T - t) * volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ} ≤
      subjForwardCirLen P T t ε := by
  set S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ}
  by_cases hS : S.Nonempty
  · have hε : ¬ maxForwardCir P T t ≤ ε := by
      rcases hS with ⟨τ, hτI, hτgt⟩
      exact not_le.mpr (lt_of_lt_of_le hτgt (forwardCirMetric_le_maxForwardCir hbdd hτI))
    have hsub : S ⊆ Icc (0 : ℝ) (sSup S) := fun τ hτ ↦
      ⟨hτ.1.1, le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hτ⟩
    have hs0 : 0 ≤ sSup S := Real.sSup_nonneg fun x ⟨hxI, _⟩ ↦ hxI.1
    have hvol : volume.real S ≤ sSup S := by
      calc volume.real S ≤ volume.real (Icc (0 : ℝ) (sSup S)) :=
            ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub)
        _ = sSup S := by
            rw [Real.volume_real_Icc, sub_zero, max_eq_left hs0]
    rw [subjForwardCirLen_def, ite_eq_right hε]
    exact mul_le_mul_of_nonneg_left hvol (sub_nonneg.mpr htT)
  · have hzero : volume.real S = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hS]
      simp
    rw [hzero, mul_zero]
    exact subjForwardCirLen_nonneg htT ε

/-- Nonnegativity of `objForwardCirLen` whenever `t ≤ T` and `0 ≤ maxForwardCir P T t`. -/
theorem objForwardCirLen_nonneg {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hM : 0 ≤ maxForwardCir P T t) :
    0 ≤ objForwardCirLen P T t := by
  rw [objForwardCirLen_def]
  refine mul_nonneg (inv_nonneg.mpr hM) ?_
  exact intervalIntegral.integral_nonneg hM fun ε _ ↦ subjForwardCirLen_nonneg htT ε

/-- Upper bound `objForwardCirLen P T t ≤ T - t` whenever `t ≤ T` and `0 < maxForwardCir P T t`.
-/
theorem objForwardCirLen_le {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hM : 0 < maxForwardCir P T t) :
    objForwardCirLen P T t ≤ T - t := by
  rw [objForwardCirLen_def]
  have hint : ∫ ε in (0 : ℝ)..maxForwardCir P T t, subjForwardCirLen P T t ε ≤
      ∫ _ in (0 : ℝ)..maxForwardCir P T t, (T - t) := by
    refine intervalIntegral.integral_mono_on hM.le (intervalIntegrable_subjForwardCirLen P htT)
      intervalIntegrable_const fun ε _ ↦ subjForwardCirLen_le htT ε
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  calc (maxForwardCir P T t)⁻¹ * ∫ ε in (0 : ℝ)..maxForwardCir P T t, subjForwardCirLen P T t ε
      ≤ (maxForwardCir P T t)⁻¹ * (maxForwardCir P T t * (T - t)) :=
        mul_le_mul_of_nonneg_left hint (inv_pos.mpr hM).le
    _ = T - t := by field_simp [hM.ne']

/-- The objective forward CIR interval lies inside `[t, T]` whenever `t ≤ T` and
`0 < maxForwardCir P T t`. -/
theorem objForwardCirInterval_subset_Icc {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hM : 0 < maxForwardCir P T t) :
    objForwardCirInterval P T t ⊆ Icc t T := by
  intro x hx
  exact ⟨hx.1, hx.2.trans (by linarith [objForwardCirLen_le (P := P) htT hM])⟩

/-- The objective forward CIR interval contains the minimal subjective interval (at $\varepsilon =
M^{\mathrm{f}}(t)$). -/
theorem minimal_subj_subset_objForwardCirInterval {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hM : 0 ≤ maxForwardCir P T t) :
    subjForwardCirInterval P T t (maxForwardCir P T t) ⊆ objForwardCirInterval P T t := by
  intro x hx
  rw [subjForwardCirInterval, subjForwardCirLen_zero_of_le le_rfl, add_zero] at hx
  exact ⟨hx.1, hx.2.trans (by linarith [objForwardCirLen_nonneg (P := P) htT hM])⟩

/-- The objective forward CIR interval is contained in the maximal subjective interval (at
$\varepsilon = 0$). -/
theorem objForwardCirInterval_subset_maximal_subj {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hM : 0 < maxForwardCir P T t) :
    objForwardCirInterval P T t ⊆ subjForwardCirInterval P T t 0 := by
  intro x hx
  have hle : objForwardCirLen P T t ≤ subjForwardCirLen P T t 0 := by
    rw [objForwardCirLen_def]
    have hint : ∫ ε in (0 : ℝ)..maxForwardCir P T t, subjForwardCirLen P T t ε ≤
        ∫ _ in (0 : ℝ)..maxForwardCir P T t, subjForwardCirLen P T t 0 := by
      refine intervalIntegral.integral_mono_on hM.le (intervalIntegrable_subjForwardCirLen P htT)
        intervalIntegrable_const fun ε hε ↦ subjForwardCirLen_antitone P htT hε.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc (maxForwardCir P T t)⁻¹ * ∫ ε in (0 : ℝ)..maxForwardCir P T t, subjForwardCirLen P T t ε
        ≤ (maxForwardCir P T t)⁻¹ * (maxForwardCir P T t * subjForwardCirLen P T t 0) :=
          mul_le_mul_of_nonneg_left hint (inv_pos.mpr hM).le
      _ = subjForwardCirLen P T t 0 := by field_simp [hM.ne']
  exact ⟨hx.1, hx.2.trans (by linarith)⟩

/-! ### 3. Efficient Lower-Bound Approximation and Monotonicity Exactness -/

/-- Change-of-variables identity:
$\frac{T - t}{M^{\mathrm{f}}(t)} \int_0^1 \delta^{\mathrm{f}}(\tau; t)\,d\tau =
\frac{1}{M^{\mathrm{f}}(t)} \int_t^T \delta(t, T')\,dT'$. -/
theorem approxObjForwardCirLen_eq_integral_cirMetric {P : ℝ → ℝ → ProbabilityMeasure E}
    {T t : ℝ} (htT : t < T) :
    approxObjForwardCirLen P T t =
      (maxForwardCir P T t)⁻¹ * ∫ T' in t..T, cirMetric P T t T' := by
  have hc : T - t ≠ 0 := sub_ne_zero.mpr htT.ne'
  have hcomp := intervalIntegral.integral_comp_mul_add (f := fun T' ↦ cirMetric P T t T')
    hc t (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hcomp
  have hcomm : (fun τ : ℝ ↦ cirMetric P T t (t + τ * (T - t))) =
      fun τ ↦ cirMetric P T t ((T - t) * τ + t) := by
    ext τ; ring_nf
  rw [approxObjForwardCirLen_def, div_eq_mul_inv, mul_assoc, mul_left_comm]
  congr 1
  calc (T - t) * ∫ τ in (0 : ℝ)..1, forwardCirMetric P T t τ
      = (T - t) * ∫ τ in (0 : ℝ)..1, cirMetric P T t ((T - t) * τ + t) := by
        simp only [forwardCirMetric_def, hcomm]
    _ = ∫ T' in t..T, cirMetric P T t T' := by
        rw [hcomp, smul_eq_mul]
        field_simp [hc]

/-- Time-integral lower-bound inequality $\tau^{\mathrm{f}}_{\mathrm{approx}}(t) \le
\tau^{\mathrm{f}}(t)$. -/
theorem approxObjForwardCirLen_le_objForwardCirLen {P : ℝ → ℝ → ProbabilityMeasure E}
    {T t : ℝ} (htT : t ≤ T) (hM : 0 < maxForwardCir P T t)
    (hmeas : AEMeasurable (forwardCirMetric P T t) (volume.restrict (Icc (0 : ℝ) 1))) :
    approxObjForwardCirLen P T t ≤ objForwardCirLen P T t := by
  have hbdd := bddAbove_of_maxForwardCir_pos hM
  rw [approxObjForwardCirLen_def, objForwardCirLen_def]
  set M := maxForwardCir P T t
  have hlayer := intervalIntegral_zero_one_eq_meas_lt hM hmeas
    (fun τ _ ↦ forwardCirMetric_nonneg P T t τ)
    (fun τ hτ ↦ forwardCirMetric_le_maxForwardCir hbdd hτ)
  have hint_meas : IntervalIntegrable
      (fun ε ↦ (T - t) * volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ})
      volume 0 M := by
    refine IntervalIntegrable.const_mul ?_ (T - t)
    have hanti : Antitone (fun ε : ℝ ↦
        volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ}) := by
      intro ε₁ ε₂ hε
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun τ hτ ↦ hτ.1))
        (measure_mono ?_)
      exact fun τ ⟨hτ1, hτ2⟩ ↦ ⟨hτ1, lt_of_le_of_lt hε hτ2⟩
    exact hanti.intervalIntegrable
  have hint_le : ∫ ε in (0 : ℝ)..M,
      (T - t) * volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ} ≤
      ∫ ε in (0 : ℝ)..M, subjForwardCirLen P T t ε :=
    intervalIntegral.integral_mono_on hM.le hint_meas (intervalIntegrable_subjForwardCirLen P htT)
      fun ε _ ↦ subjForwardCirLen_ge_mul_meas htT hbdd
  calc ((T - t) / M) * ∫ τ in (0 : ℝ)..1, forwardCirMetric P T t τ
      = M⁻¹ * ((T - t) * ∫ ε in (0 : ℝ)..M,
          volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ}) := by
        rw [hlayer]; ring
    _ = M⁻¹ * ∫ ε in (0 : ℝ)..M,
          (T - t) * volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ} := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ M⁻¹ * ∫ ε in (0 : ℝ)..M, subjForwardCirLen P T t ε :=
        mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hM).le

/-- The approximate objective forward CIR interval is contained in the exact objective forward CIR
interval. -/
theorem approxObjForwardCirInterval_subset_objForwardCirInterval
    {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hM : 0 < maxForwardCir P T t)
    (hmeas : AEMeasurable (forwardCirMetric P T t) (volume.restrict (Icc (0 : ℝ) 1))) :
    approxObjForwardCirInterval P T t ⊆ objForwardCirInterval P T t := by
  intro x hx
  exact ⟨hx.1, hx.2.trans (by
    linarith [approxObjForwardCirLen_le_objForwardCirLen htT hM hmeas])⟩

/-- If $\delta^{\mathrm{f}}(\cdot; t)$ is nonincreasing on $[0, 1]$, its maximum occurs
at $\tau = 0$ and equals $\delta(t, t) = \mathcal{P}(p_t^{\mathrm{s}}, p_t^{\mathrm{f}})$.
-/
theorem maxForwardCir_eq_zero_of_antitoneOn {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (hanti : AntitoneOn (forwardCirMetric P T t) (Icc 0 1)) :
    maxForwardCir P T t = aciMetric (P t T) (P t t) := by
  rw [← forwardCirMetric_zero_eq_aciMetric P T t, maxForwardCir_def]
  apply le_antisymm
  · refine csSup_le ⟨forwardCirMetric P T t 0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact hanti ⟨le_rfl, zero_le_one⟩ hτ hτ.1
  · refine le_csSup ⟨forwardCirMetric P T t 0, ?_⟩ (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
    rintro _ ⟨τ, hτ, rfl⟩
    exact hanti ⟨le_rfl, zero_le_one⟩ hτ hτ.1

private lemma subjForwardCirLen_eq_mul_meas_of_antitoneOn {P : ℝ → ℝ → ProbabilityMeasure E}
    {T t ε : ℝ} (hanti : AntitoneOn (forwardCirMetric P T t) (Icc 0 1))
    (hεM : ε < maxForwardCir P T t) :
    subjForwardCirLen P T t ε =
      (T - t) * volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ} := by
  set S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ}
  have hS_ne : S.Nonempty := by
    have h0 : forwardCirMetric P T t 0 = maxForwardCir P T t := by
      rw [forwardCirMetric_zero_eq_aciMetric, maxForwardCir_eq_zero_of_antitoneOn hanti]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, h0 ▸ hεM⟩
  set s := sSup S
  have hs0 : 0 ≤ s := Real.sSup_nonneg fun τ ⟨hτI, _⟩ ↦ hτI.1
  have hIco : Ico (0 : ℝ) s ⊆ S := by
    intro τ ⟨hτ0, hτs⟩
    obtain ⟨τ', hτ'S, hττ'⟩ := exists_lt_of_lt_csSup hS_ne hτs
    have hτ1 : τ ≤ 1 := hττ'.le.trans hτ'S.1.2
    exact ⟨⟨hτ0, hτ1⟩, lt_of_lt_of_le hτ'S.2 (hanti ⟨hτ0, hτ1⟩ hτ'S.1 hττ'.le)⟩
  have hIcc : S ⊆ Icc (0 : ℝ) s := fun τ hτ ↦
    ⟨hτ.1.1, le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hτ⟩
  have hvol_lo : ENNReal.ofReal s ≤ volume S := by
    rw [← sub_zero s, ← Real.volume_Ico]
    exact measure_mono hIco
  have hvol_hi : volume S ≤ ENNReal.ofReal s := by
    rw [← sub_zero s, ← Real.volume_Icc]
    exact measure_mono hIcc
  have hvol : volume.real S = s := by
    rw [measureReal_def, le_antisymm hvol_hi hvol_lo, ENNReal.toReal_ofReal hs0]
  rw [subjForwardCirLen_def, ite_eq_right (not_le.mpr hεM), hvol]

/-- Sufficiency of monotonicity for exactness of the forward time-integral approximation: if
`forwardCirMetric P T t` is nonincreasing on `[0, 1]`, then
`approxObjForwardCirLen P T t = objForwardCirLen P T t`. -/
theorem approxObjForwardCirLen_eq_objForwardCirLen_of_antitoneOn
    {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ} (hM : 0 < maxForwardCir P T t)
    (hanti : AntitoneOn (forwardCirMetric P T t) (Icc 0 1)) :
    approxObjForwardCirLen P T t = objForwardCirLen P T t := by
  set M := maxForwardCir P T t
  have hbdd : BddAbove (forwardCirMetric P T t '' Icc 0 1) := by
    refine ⟨forwardCirMetric P T t 0, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact hanti ⟨le_rfl, zero_le_one⟩ hτ hτ.1
  have hmeas : AEMeasurable (forwardCirMetric P T t) (volume.restrict (Icc (0 : ℝ) 1)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Icc hanti
  have hlayer := intervalIntegral_zero_one_eq_meas_lt hM hmeas
    (fun τ _ ↦ forwardCirMetric_nonneg P T t τ)
    (fun τ hτ ↦ forwardCirMetric_le_maxForwardCir hbdd hτ)
  have happrox : approxObjForwardCirLen P T t =
      M⁻¹ * ∫ ε in (0 : ℝ)..M,
        (T - t) * volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T t τ} := by
    rw [approxObjForwardCirLen_def, hlayer, intervalIntegral.integral_const_mul, div_eq_mul_inv]
    ring
  rw [happrox, objForwardCirLen_def]
  congr 1
  rw [intervalIntegral.integral_of_le hM.le, intervalIntegral.integral_of_le hM.le]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have h_ne : ∀ᵐ ε : ℝ, ε ≠ M := by
    rw [ae_iff]
    simp
  filter_upwards [h_ne] with ε hεM_ne
  intro hε_mem
  have hε_lt : ε < M := lt_of_le_of_ne hε_mem.2 hεM_ne
  rw [subjForwardCirLen_eq_mul_meas_of_antitoneOn hanti hε_lt]

/-- Sharp equality characterization under upper semicontinuity (in particular continuity):
equality `approxObjForwardCirLen = objForwardCirLen` holds if and only if
`forwardCirMetric P T t` is nonincreasing on `[0, 1]`. -/
theorem approxObjForwardCirLen_eq_objForwardCirLen_iff_antitoneOn
    {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ} (htT : t ≤ T) (hM : 0 < maxForwardCir P T t)
    (husc : UpperSemicontinuousOn (forwardCirMetric P T t) (Icc 0 1))
    (hmeas : AEMeasurable (forwardCirMetric P T t) (volume.restrict (Icc (0 : ℝ) 1))) :
    approxObjForwardCirLen P T t = objForwardCirLen P T t ↔
      AntitoneOn (forwardCirMetric P T t) (Icc 0 1) := by
  refine ⟨fun heq ↦ ?_,
    fun hanti ↦ approxObjForwardCirLen_eq_objForwardCirLen_of_antitoneOn hM hanti⟩
  have htT_lt : t < T := lt_of_le_of_maxForwardCir_pos htT hM
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨τ₀, _, hmax⟩ := husc.exists_isMaxOn hIcc_ne isCompact_Icc
  have hbdd : BddAbove (forwardCirMetric P T t '' Icc 0 1) :=
    ⟨forwardCirMetric P T t τ₀, fun _ ⟨τ, hτ, h⟩ ↦ h ▸ hmax hτ⟩
  by_contra hnot
  simp only [AntitoneOn, not_forall, not_le] at hnot
  rcases hnot with ⟨a, ha, b, hb, hab_le, hab_lt⟩
  have hab : a < b := lt_of_le_of_ne hab_le (fun h ↦ by subst h; exact lt_irrefl _ hab_lt)
  let f := forwardCirMetric P T t
  let M := maxForwardCir P T t
  let ε₁ := (f a + f b) / 2
  have hfa_lt : f a < ε₁ := by dsimp only [f, ε₁]; linarith
  have hε₁_lt : ε₁ < f b := by dsimp only [f, ε₁]; linarith
  have hnhds : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] a, f x < ε₁ := husc a ha ε₁ hfa_lt
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  set c := min b (a + r)
  have hac : a < c := lt_min hab (lt_add_of_pos_right a hr0)
  have hc1 : c ≤ 1 := (min_le_left b _).trans hb.2
  have hc_le_b : c ≤ b := min_le_left b (a + r)
  have hsub_ball : Ico a c ⊆ Metric.ball a r ∩ Icc (0 : ℝ) 1 := by
    intro x hx
    refine ⟨?_, ⟨ha.1.trans hx.1, hx.2.le.trans hc1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr (hx.2.trans_le (min_le_right b _))) le_rfl
  have hJ_lt : ∀ x ∈ Ico a c, f x < ε₁ := fun x hx ↦ hr (hsub_ball hx)
  set η := c - a
  have hη : 0 < η := sub_pos.mpr hac
  have hgap : ∀ ε ∈ Ioo ε₁ (f b),
      (T - t) * volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < f τ} + (T - t) * η ≤
        subjForwardCirLen P T t ε := by
    intro ε hε
    set S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | ε < f τ}
    have hbS : b ∈ S := ⟨hb, hε.2⟩
    have hεM : ¬ M ≤ ε :=
      not_le.mpr (lt_of_lt_of_le hε.2 (forwardCirMetric_le_maxForwardCir hbdd hb))
    have hS_sub : S ⊆ Icc (0 : ℝ) (sSup S) \ Ico a c := by
      intro τ hτ
      refine ⟨⟨hτ.1.1, le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hτ⟩, fun hτJ ↦ ?_⟩
      exact absurd hτ.2 (not_lt.mpr ((hJ_lt τ hτJ).trans hε.1).le)
    have hJ_sub : Ico a c ⊆ Icc (0 : ℝ) (sSup S) := by
      intro x hx
      refine ⟨ha.1.trans hx.1, hx.2.le.trans (hc_le_b.trans (le_csSup ⟨1, fun y hy ↦ hy.1.2⟩ hbS))⟩
    have hs0 : 0 ≤ sSup S := Real.sSup_nonneg fun x ⟨hxI, _⟩ ↦ hxI.1
    have hvol_le : volume.real S ≤ sSup S - η := by
      calc volume.real S ≤ volume.real (Icc (0 : ℝ) (sSup S) \ Ico a c) :=
            ENNReal.toReal_mono
              (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sdiff_subset))
              (measure_mono hS_sub)
        _ = volume.real (Icc (0 : ℝ) (sSup S)) - volume.real (Ico a c) :=
            measureReal_sdiff hJ_sub measurableSet_Ico measure_Icc_lt_top.ne
        _ = sSup S - η := by
            rw [Real.volume_real_Icc, sub_zero, max_eq_left hs0, Real.volume_real_Ico,
              max_eq_left hη.le]
    rw [subjForwardCirLen_def, ite_eq_right hεM]
    have hTt : 0 < T - t := sub_pos.mpr htT_lt
    nlinarith
  have hlayer := intervalIntegral_zero_one_eq_meas_lt hM hmeas
    (fun τ _ ↦ forwardCirMetric_nonneg P T t τ)
    (fun τ hτ ↦ forwardCirMetric_le_maxForwardCir hbdd hτ)
  let lhsFn : ℝ → ℝ := fun ε ↦ (T - t) * volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < f τ}
  have hint_lhs : IntervalIntegrable lhsFn volume 0 M := by
    refine IntervalIntegrable.const_mul ?_ (T - t)
    have hanti_vol : Antitone (fun ε : ℝ ↦ volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < f τ}) := by
      intro ε₁' ε₂' hε'
      exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun τ hτ ↦ hτ.1))
        (measure_mono fun τ ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_lt hε' h2⟩)
    exact hanti_vol.intervalIntegrable
  have hint_rhs : IntervalIntegrable (subjForwardCirLen P T t) volume 0 M :=
    intervalIntegrable_subjForwardCirLen P htT
  have hIoo_sub : Ioo ε₁ (f b) ⊆ Ioc (0 : ℝ) M := by
    intro ε hε
    have hfa_nn : 0 ≤ f a := forwardCirMetric_nonneg P T t a
    have hfb_le : f b ≤ M := forwardCirMetric_le_maxForwardCir hbdd hb
    have hε₁_pos : 0 < ε₁ := by dsimp only [f, ε₁]; linarith
    exact ⟨hε₁_pos.trans hε.1, hε.2.le.trans hfb_le⟩
  have hdiff_nn : ∀ ε ∈ Ioc (0 : ℝ) M, 0 ≤ subjForwardCirLen P T t ε - lhsFn ε := fun ε _ ↦
    sub_nonneg.mpr (subjForwardCirLen_ge_mul_meas htT hbdd)
  have hdiff_int : IntegrableOn (fun ε ↦ subjForwardCirLen P T t ε - lhsFn ε) (Ioc 0 M) :=
    (hint_rhs.sub hint_lhs).1
  have hconst_le : ∫ _ in Ioo ε₁ (f b), (T - t) * η ≤
      ∫ ε in Ioo ε₁ (f b), (subjForwardCirLen P T t ε - lhsFn ε) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hdiff_int.mono_set hIoo_sub) measurableSet_Ioo fun ε hε ↦ ?_
    linarith [hgap ε hε]
  have hmono_set : ∫ ε in Ioo ε₁ (f b), (subjForwardCirLen P T t ε - lhsFn ε) ≤
      ∫ ε in Ioc (0 : ℝ) M, (subjForwardCirLen P T t ε - lhsFn ε) :=
    setIntegral_mono_set hdiff_int (ae_restrict_of_forall_mem measurableSet_Ioc hdiff_nn)
      (Eventually.of_forall fun _ h ↦ hIoo_sub h)
  have hstrict : 0 < ∫ ε in (0 : ℝ)..M, (subjForwardCirLen P T t ε - lhsFn ε) := by
    rw [intervalIntegral.integral_of_le hM.le]
    have hpos_const : 0 < ∫ _ in Ioo ε₁ (f b), (T - t) * η := by
      rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      have hTt : 0 < T - t := sub_pos.mpr htT_lt
      have hfb_ε₁ : 0 < f b - ε₁ := sub_pos.mpr hε₁_lt
      rw [max_eq_left hfb_ε₁.le]
      positivity
    exact hpos_const.trans_le (hconst_le.trans hmono_set)
  have hlt_int : ∫ ε in (0 : ℝ)..M, lhsFn ε < ∫ ε in (0 : ℝ)..M, subjForwardCirLen P T t ε := by
    have hsub : ∫ ε in (0 : ℝ)..M, (subjForwardCirLen P T t ε - lhsFn ε) =
        (∫ ε in (0 : ℝ)..M, subjForwardCirLen P T t ε) - ∫ ε in (0 : ℝ)..M, lhsFn ε :=
      intervalIntegral.integral_sub hint_rhs hint_lhs
    linarith
  have hlt_len : approxObjForwardCirLen P T t < objForwardCirLen P T t := by
    have heq_approx : approxObjForwardCirLen P T t = M⁻¹ * ∫ ε in (0 : ℝ)..M, lhsFn ε := by
      rw [approxObjForwardCirLen_def, hlayer]
      simp only [lhsFn, intervalIntegral.integral_const_mul]
      ring
    rw [heq_approx, objForwardCirLen_def]
    exact mul_lt_mul_of_pos_left hlt_int (inv_pos.mpr hM)
  exact hlt_len.ne heq

/-- Strict lower-bound gap: when `forwardCirMetric P T t` is upper semicontinuous (for example
continuous) and fails `AntitoneOn`, `approxObjForwardCirLen P T t < objForwardCirLen P T t`. -/
theorem approxObjForwardCirLen_lt_objForwardCirLen_of_not_antitoneOn
    {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ} (htT : t ≤ T) (hM : 0 < maxForwardCir P T t)
    (husc : UpperSemicontinuousOn (forwardCirMetric P T t) (Icc 0 1))
    (hmeas : AEMeasurable (forwardCirMetric P T t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hnot : ¬ AntitoneOn (forwardCirMetric P T t) (Icc 0 1)) :
    approxObjForwardCirLen P T t < objForwardCirLen P T t :=
  lt_of_le_of_ne (approxObjForwardCirLen_le_objForwardCirLen htT hM hmeas)
    (mt (approxObjForwardCirLen_eq_objForwardCirLen_iff_antitoneOn htT hM husc hmeas).mp hnot)

end ForwardCIR

/-! ### 4. Scale-Invariant Objective Length Under Arbitrarily Small Maximum Deficit -/

section SmallAciForwardInflation

/-- Unit-variance Gaussian posterior family parameterized by amplitude `η > 0`, realizing
linearly decaying forward relative entropy `forwardCirMetric = η * (1 - τ)` on `[0, 1]`. -/
noncomputable def smallAciForwardGaussianFamily (η T t₀ _t T' : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal (if T' < T then √(2 * η * max 0 ((T - T') / (T - t₀))) else 0) 1)
    |>.toProbabilityMeasure

/-- Even when the maximum forward information deficit $M^{\mathrm{f}}(t) = \eta$ lies below any
prescribed positive cutoff $\zeta > 0$, both `approxObjForwardCirLen` and `objForwardCirLen`
remain equal to $(T - t) / 2 > 0$, whereas `subjForwardCirLen` vanishes for every $\varepsilon \ge
\zeta$. -/
theorem smallAciForwardGaussianFamily_inflation {η ζ T t : ℝ} (hη : 0 < η) (hηζ : η < ζ)
    (htT : t < T) :
    let P := smallAciForwardGaussianFamily η T t
    aciMetric (P t T) (P t t) = η ∧
    maxForwardCir P T t = η ∧
    maxForwardCir P T t < ζ ∧
    approxObjForwardCirLen P T t = (T - t) / 2 ∧
    objForwardCirLen P T t = (T - t) / 2 ∧
    (∀ ε ≥ ζ, subjForwardCirLen P T t ε = 0) := by
  intro P
  have hTt : 0 < T - t := sub_pos.mpr htT
  have hmetric : ∀ τ ∈ Icc (0 : ℝ) 1, forwardCirMetric P T t τ = η * (1 - τ) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
    · simp
    · have hlt : t + τ * (T - t) < T := by nlinarith
      have h1 : P t T = (gaussianReal 0 1).toProbabilityMeasure :=
        Subtype.ext (by simp [P, smallAciForwardGaussianFamily])
      have hratio : (T - (t + τ * (T - t))) / (T - t) = 1 - τ := by
        field_simp [hTt.ne']; ring
      have hnn : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
      have h2 : P t (t + τ * (T - t)) =
          (gaussianReal (√(2 * η * (1 - τ))) 1).toProbabilityMeasure := by
        apply Subtype.ext
        simp [P, smallAciForwardGaussianFamily, hlt, hratio, max_eq_right hnn]
      rw [forwardCirMetric_def, cirMetric_def, aciMetric_def, aciDivergence_def, h1, h2,
        Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
        toReal_klDiv_gaussianReal_same_var 0 _ (v := 1) one_ne_zero]
      have hsq : (√(2 * η * (1 - τ))) ^ 2 = 2 * η * (1 - τ) := Real.sq_sqrt (by positivity)
      simp only [zero_sub, neg_sq, NNReal.coe_one, hsq]; ring
  have hanti : AntitoneOn (forwardCirMetric P T t) (Icc 0 1) := fun a ha b hb hab ↦ by
    rw [hmetric a ha, hmetric b hb]; nlinarith
  have haci : aciMetric (P t T) (P t t) = η := by
    rw [← forwardCirMetric_zero_eq_aciMetric P T t, hmetric 0 ⟨le_rfl, zero_le_one⟩]; ring
  have hmax : maxForwardCir P T t = η :=
    (maxForwardCir_eq_zero_of_antitoneOn hanti).trans haci
  have hint : ∫ τ in (0 : ℝ)..1, forwardCirMetric P T t τ = η / 2 := by
    have hcongr : ∫ τ in (0 : ℝ)..1, forwardCirMetric P T t τ =
        ∫ τ in (0 : ℝ)..1, (η - η * τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      rw [hmetric τ hτ]; ring
    have hi2 : IntervalIntegrable (fun τ : ℝ ↦ η * τ) volume 0 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, smul_eq_mul]; ring
  have happrox : approxObjForwardCirLen P T t = (T - t) / 2 := by
    rw [approxObjForwardCirLen_def, hmax, hint]; field_simp [hη.ne']
  have hobj : objForwardCirLen P T t = (T - t) / 2 := by
    rw [← approxObjForwardCirLen_eq_objForwardCirLen_of_antitoneOn (hmax ▸ hη) hanti, happrox]
  refine ⟨haci, hmax, hmax ▸ hηζ, happrox, hobj, fun ε hε ↦ subjForwardCirLen_zero_of_le ?_⟩
  linarith

end SmallAciForwardInflation

end Papers.arxiv_2510_21889
