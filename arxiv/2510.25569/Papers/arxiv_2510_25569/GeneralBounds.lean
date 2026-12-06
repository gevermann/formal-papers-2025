module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Leblanc, Pascal Germain, "A
   Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes",
   arXiv:2510.25569, https://arxiv.org/abs/2510.25569. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25569.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Stochastic-to-Deterministic Relation and Triple Bounds

This module formalizes Section 3.1 of Benjamin Leblanc and Pascal Germain, *"A Framework for
Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes"* (`arXiv:2510.25569`,
`main.tex:284-363`, proofs in `main.tex:830-844, 898-922`).

## Main results

* `stochasticRisk_eq_errorCondRisk_mul_add`: law of total expectation decomposing the stochastic
  risk as `c_D^Q(h) * L_D(h) + b_D^Q(h) * (1 - L_D(h))` (`main.tex:306, 835-841`).
* `stochastic_deterministic_relation`: Proposition 1 (`prop:general`, `main.tex:293-299`),
  expressing `L_D(h) = (𝔼_{h' ∼ Q} L_D(h') - b_D^Q(h)) / (c_D^Q(h) - b_D^Q(h))` whenever
  `c_D^Q(h) ≠ b_D^Q(h)`.
* `deterministicRisk_le_div_of_bounds`, `deterministicRisk_le_two_mul_stochasticRisk`:
  deterministic S2D upper bound from lower bounds on `b_D^Q(h)` and `c_D^Q(h)`, including the
  factor-2 specialization (`main.tex:406`).
* `triple_bound_single`, `triple_bound_single_compl`: Corollary 1 (`cor:triple-single`,
  `main.tex:326-339`), combining three PAC-Bayes bounds via a union bound.
* `triple_bound`: repaired Corollary 2 (`cor:triple`, `main.tex:348-363`) with the intended lower
  bound `cBound S Q h ≤ c_D^Q(h)`.
* `triple_bound_literal_counterexample`: compiling counterexample refuting the literal typographic
  hypothesis `c̃_S^Q ≥ c̃_S^Q` printed at `main.tex:352`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2510_25569

section GeneralRelation

variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]

/-- Tonelli/Fubini interchange for stochastic risk: for a jointly measurable `[0, 1]`-valued loss,
`𝔼_{h' ∼ Q} L_D(h') = 𝔼_{z ∼ D} 𝔼_{h' ∼ Q} ℓ(h', z)` (`main.tex:834`). -/
theorem stochasticRisk_eq_integral_pointwise {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (Q : Measure H) [IsProbabilityMeasure Q] :
    stochasticRisk ℓ D Q = ∫ z, pointwiseStochasticRisk ℓ Q z ∂D := by
  have hint : Integrable (Function.uncurry ℓ) (Q.prod D) :=
    Integrable.of_mem_Icc 0 1 hℓ.aemeasurable (ae_of_all _ fun p => hℓ01 p.1 p.2)
  rw [stochasticRisk_eq_integral]
  simp_rw [deterministicRisk_eq_integral, pointwiseStochasticRisk_eq_integral]
  exact integral_integral_swap hint

/-- Product of event probability and conditional expectation equals the restricted set integral. -/
private theorem measureReal_mul_integral_cond {D : Measure Z} [IsProbabilityMeasure D]
    {A : Set Z} {g : Z → ℝ} :
    D.real A * (∫ z, g z ∂(D[|A])) = ∫ z in A, g z ∂D := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc]
  by_cases hA : D A = 0
  · have hzero : D.restrict A = 0 := Measure.restrict_zero_set hA
    simp [measureReal_def, hA, hzero]
  · have htop : D A ≠ ⊤ := measure_ne_top D A
    have hpos : D.real A ≠ 0 := by
      rw [measureReal_def]
      exact ENNReal.toReal_ne_zero.mpr ⟨hA, htop⟩
    rw [ENNReal.toReal_inv, ← measureReal_def, mul_inv_cancel₀ hpos, one_mul]

/-- Law of total expectation decomposing the stochastic risk via the conditional risks on correct
and incorrect predictions of `h` (`main.tex:306, 835-841`):
`𝔼_{h' ∼ Q} L_D(h') = c_D^Q(h) * L_D(h) + b_D^Q(h) * (1 - L_D(h))`. -/
theorem stochasticRisk_eq_errorCondRisk_mul_add {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (Q : Measure H) [IsProbabilityMeasure Q]
    (h : H) (hbin : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1) :
    stochasticRisk ℓ D Q =
      errorCondRisk ℓ D Q h * deterministicRisk ℓ D h +
        correctCondRisk ℓ D Q h * (1 - deterministicRisk ℓ D h) := by
  have hℓh : Measurable (ℓ h) := hℓ.comp (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet (errorSet ℓ h) := measurableSet_errorSet hℓh
  have hg_meas : Measurable (pointwiseStochasticRisk ℓ Q) :=
    measurable_pointwiseStochasticRisk hℓ hℓ01 Q
  have hg_int : Integrable (pointwiseStochasticRisk ℓ Q) D :=
    Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable
      (ae_of_all _ fun z => pointwiseStochasticRisk_mem_Icc hℓ01 Q
        (hℓ.comp (measurable_id.prodMk measurable_const)))
  have hL : deterministicRisk ℓ D h = D.real (errorSet ℓ h) :=
    deterministicRisk_eq_measureReal_errorSet hℓh hbin
  have hcompl : 1 - deterministicRisk ℓ D h = D.real (correctSet ℓ h) := by
    rw [correctSet_eq_compl_errorSet hbin, probReal_compl_eq_one_sub hE, hL]
  rw [stochasticRisk_eq_integral_pointwise hℓ hℓ01 D Q,
    ← integral_add_compl hE hg_int, ← correctSet_eq_compl_errorSet hbin,
    errorCondRisk_eq_integral, correctCondRisk_eq_integral, hcompl, hL,
    mul_comm (∫ z, _ ∂(D[|errorSet ℓ h])), mul_comm (∫ z, _ ∂(D[|correctSet ℓ h])),
    measureReal_mul_integral_cond, measureReal_mul_integral_cond]

/-- **Proposition 1 (Stochastic-deterministic relation, `prop:general`, `main.tex:293-299`)**:
for any data distribution `D`, distribution `Q` over `H`, and binary-loss classifier `h` with
`c_D^Q(h) ≠ b_D^Q(h)`,
`L_D(h) = (𝔼_{h' ∼ Q} L_D(h') - b_D^Q(h)) / (c_D^Q(h) - b_D^Q(h))`. -/
theorem stochastic_deterministic_relation {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (Q : Measure H) [IsProbabilityMeasure Q]
    (h : H) (hbin : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1)
    (hcb : errorCondRisk ℓ D Q h ≠ correctCondRisk ℓ D Q h) :
    deterministicRisk ℓ D h =
      (stochasticRisk ℓ D Q - correctCondRisk ℓ D Q h) /
        (errorCondRisk ℓ D Q h - correctCondRisk ℓ D Q h) := by
  have htot := stochasticRisk_eq_errorCondRisk_mul_add hℓ hℓ01 D Q h hbin
  rw [eq_div_iff (sub_ne_zero.mpr hcb)]
  linarith

/-- Core algebraic S2D upper bound: from any upper bound `LBound` on `stochasticRisk ℓ D Q` and
lower bounds `bBound ≤ b_D^Q(h)`, `cBound ≤ c_D^Q(h)` with `bBound < cBound`, we obtain
`L_D(h) ≤ (LBound - bBound) / (cBound - bBound)`. Holds unconditionally without requiring
`c_D^Q(h) ≠ b_D^Q(h)`. -/
theorem deterministicRisk_le_div_of_bounds {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (Q : Measure H) [IsProbabilityMeasure Q]
    (h : H) (hbin : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1)
    {LBound bBound cBound : ℝ}
    (hL : stochasticRisk ℓ D Q ≤ LBound)
    (hb : bBound ≤ correctCondRisk ℓ D Q h)
    (hc : cBound ≤ errorCondRisk ℓ D Q h)
    (hbc : bBound < cBound) :
    deterministicRisk ℓ D h ≤ (LBound - bBound) / (cBound - bBound) := by
  have htot := stochasticRisk_eq_errorCondRisk_mul_add hℓ hℓ01 D Q h hbin
  have hp : deterministicRisk ℓ D h ∈ Icc (0 : ℝ) 1 :=
    Cslib.MachineLearning.trueRisk_mem_Icc ℓ D (hℓ01 h)
  rw [le_div_iff₀ (sub_pos.mpr hbc)]
  have h1 : deterministicRisk ℓ D h * (cBound - bBound) ≤
      deterministicRisk ℓ D h * (errorCondRisk ℓ D Q h - bBound) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hc bBound) hp.1
  have h2 : 0 ≤ (1 - deterministicRisk ℓ D h) * (correctCondRisk ℓ D Q h - bBound) :=
    mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hb)
  linarith

/-- The general S2D bound stated via the `IsS2DBound` predicate (`main.tex:277-282`). -/
theorem isS2DBound_of_condRisk_bounds {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (Q : Measure H) [IsProbabilityMeasure Q]
    (h : H) (hbin : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1)
    {bBound cBound : ℝ}
    (hb : bBound ≤ correctCondRisk ℓ D Q h)
    (hc : cBound ≤ errorCondRisk ℓ D Q h)
    (hbc : bBound < cBound) :
    IsS2DBound ℓ D Q h (fun r => (r - bBound) / (cBound - bBound)) :=
  (isS2DBound_iff ..).mpr
    (deterministicRisk_le_div_of_bounds hℓ hℓ01 D Q h hbin le_rfl hb hc hbc)

/-- Classical factor-2 S2D bound (`main.tex:406, 453, 486`): whenever `b_D^Q(h) ≥ 0` and
`c_D^Q(h) ≥ 1 / 2`, we have `L_D(h) ≤ 2 * 𝔼_{h' ∼ Q} L_D(h')`. -/
theorem deterministicRisk_le_two_mul_stochasticRisk {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (Q : Measure H) [IsProbabilityMeasure Q]
    (h : H) (hbin : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1)
    (hb : 0 ≤ correctCondRisk ℓ D Q h)
    (hc : (1 / 2 : ℝ) ≤ errorCondRisk ℓ D Q h) :
    deterministicRisk ℓ D h ≤ 2 * stochasticRisk ℓ D Q := by
  have hbound := deterministicRisk_le_div_of_bounds hℓ hℓ01 D Q h hbin le_rfl hb hc (by norm_num)
  have hring : (stochasticRisk ℓ D Q - 0) / ((1 / 2 : ℝ) - 0) = 2 * stochasticRisk ℓ D Q := by
    ring
  linarith

end GeneralRelation

/-- Converts an outer-measure failure-event upper bound `μ B ≤ ENNReal.ofReal δ` (`0 ≤ δ`) into
a lower bound `ENNReal.ofReal (1 - δ) ≤ μ Bᶜ`, requiring no measurability hypothesis on `B`. -/
theorem prob_compl_ge_one_sub_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : μ B ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1 - δ) ≤ μ Bᶜ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hδ1)]
    exact zero_le
  · have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ1.le) hδ, sub_add_cancel, ENNReal.ofReal_one]
    have huniv : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ ≤ μ Bᶜ + ENNReal.ofReal δ := by
      calc ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ
          = μ Set.univ := by rw [← h1eq, measure_univ]
        _ = μ (Bᶜ ∪ B) := by rw [Set.compl_union_self]
        _ ≤ μ Bᶜ + μ B := measure_union_le _ _
        _ ≤ μ Bᶜ + ENNReal.ofReal δ := add_le_add le_rfl hB
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top huniv

section TripleBounds

variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]

/-- **Corollary 1 (Triple bound — Single hypothesis, failure-probability form,
`cor:triple-single`, `main.tex:326-339`)**: requires no measurability assumptions on the random
bound functionals `LBound, bBound, cBound`. -/
theorem triple_bound_single_compl {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (h : H) (hbin : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1)
    {m : ℕ} {δ₁ δ₂ δ₃ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (LBound bBound cBound : (Fin m → Z) → Measure H → ℝ)
    (h1 : Measure.pi (fun _ : Fin m => D)
      {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧ LBound S Q < stochasticRisk ℓ D Q} ≤
        ENNReal.ofReal δ₁)
    (h2 : Measure.pi (fun _ : Fin m => D)
      {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧ correctCondRisk ℓ D Q h < bBound S Q} ≤
        ENNReal.ofReal δ₂)
    (h3 : Measure.pi (fun _ : Fin m => D)
      {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧ errorCondRisk ℓ D Q h < cBound S Q} ≤
        ENNReal.ofReal δ₃)
    (h4 : ∀ S (Q : Measure H), IsProbabilityMeasure Q → bBound S Q < cBound S Q) :
    Measure.pi (fun _ : Fin m => D)
      {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧
        (LBound S Q - bBound S Q) / (cBound S Q - bBound S Q) < deterministicRisk ℓ D h} ≤
      ENNReal.ofReal (δ₁ + δ₂ + δ₃) := by
  set μS := Measure.pi (fun _ : Fin m => D)
  set B₁ := {S : Fin m → Z | ∃ Q : Measure H, IsProbabilityMeasure Q ∧
    LBound S Q < stochasticRisk ℓ D Q}
  set B₂ := {S : Fin m → Z | ∃ Q : Measure H, IsProbabilityMeasure Q ∧
    correctCondRisk ℓ D Q h < bBound S Q}
  set B₃ := {S : Fin m → Z | ∃ Q : Measure H, IsProbabilityMeasure Q ∧
    errorCondRisk ℓ D Q h < cBound S Q}
  have hsub : {S : Fin m → Z | ∃ Q : Measure H, IsProbabilityMeasure Q ∧
      (LBound S Q - bBound S Q) / (cBound S Q - bBound S Q) < deterministicRisk ℓ D h} ⊆
        B₁ ∪ B₂ ∪ B₃ := by
    intro S hS
    obtain ⟨Q, hQ, hlt⟩ := hS
    by_contra hnot
    simp only [B₁, B₂, B₃, Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and,
      not_lt] at hnot
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hnot
    have hle := deterministicRisk_le_div_of_bounds hℓ hℓ01 D Q h hbin
      (hn1 Q hQ) (hn2 Q hQ) (hn3 Q hQ) (h4 S Q hQ)
    linarith
  calc μS {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧
        (LBound S Q - bBound S Q) / (cBound S Q - bBound S Q) < deterministicRisk ℓ D h}
      ≤ μS (B₁ ∪ B₂ ∪ B₃) := measure_mono hsub
    _ ≤ μS (B₁ ∪ B₂) + μS B₃ := measure_union_le _ _
    _ ≤ (μS B₁ + μS B₂) + μS B₃ := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ + ENNReal.ofReal δ₃ :=
        add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (δ₁ + δ₂ + δ₃) := by
        rw [← ENNReal.ofReal_add hδ₁ hδ₂, ← ENNReal.ofReal_add (add_nonneg hδ₁ hδ₂) hδ₃]

/-- **Corollary 1 (Triple bound — Single hypothesis, `1 - δ` form without measurability,
`cor:triple-single`, `main.tex:326-339`)**: derives the `1 - (δ₁ + δ₂ + δ₃)` bound directly from
the failure-probability bounds without measurability assumptions. -/
theorem triple_bound_single_of_compl {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (h : H) (hbin : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1)
    {m : ℕ} {δ₁ δ₂ δ₃ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (LBound bBound cBound : (Fin m → Z) → Measure H → ℝ)
    (h1 : Measure.pi (fun _ : Fin m => D)
      {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧ LBound S Q < stochasticRisk ℓ D Q} ≤
        ENNReal.ofReal δ₁)
    (h2 : Measure.pi (fun _ : Fin m => D)
      {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧ correctCondRisk ℓ D Q h < bBound S Q} ≤
        ENNReal.ofReal δ₂)
    (h3 : Measure.pi (fun _ : Fin m => D)
      {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧ errorCondRisk ℓ D Q h < cBound S Q} ≤
        ENNReal.ofReal δ₃)
    (h4 : ∀ S (Q : Measure H), IsProbabilityMeasure Q → bBound S Q < cBound S Q) :
    ENNReal.ofReal (1 - (δ₁ + δ₂ + δ₃)) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ Q : Measure H, IsProbabilityMeasure Q →
        deterministicRisk ℓ D h ≤
          (LBound S Q - bBound S Q) / (cBound S Q - bBound S Q)} := by
  have hbad := triple_bound_single_compl hℓ hℓ01 D h hbin hδ₁ hδ₂ hδ₃ LBound bBound cBound
    h1 h2 h3 h4
  have hge := prob_compl_ge_one_sub_of_le (by linarith) hbad
  refine hge.trans (measure_mono fun S hS Q hQ => ?_)
  by_contra hnot
  exact hS ⟨Q, hQ, lt_of_not_ge hnot⟩

/-- **Corollary 1 (Triple bound — Single hypothesis, `cor:triple-single`, `main.tex:326-339`)**:
given three simultaneous PAC-Bayes bounds holding with probabilities at least `1 - δ₁`, `1 - δ₂`,
`1 - δ₃` and `cBound S Q > bBound S Q`, the deterministic risk of a fixed hypothesis `h` is
bounded by `(LBound S Q - bBound S Q) / (cBound S Q - bBound S Q)` for all `Q` simultaneously
with probability at least `1 - (δ₁ + δ₂ + δ₃)`. -/
theorem triple_bound_single {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    (h : H) (hbin : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1)
    {m : ℕ} {δ₁ δ₂ δ₃ : ℝ}
    (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) (hδ₃ : δ₃ ∈ Icc (0 : ℝ) 1)
    (LBound bBound cBound : (Fin m → Z) → Measure H → ℝ)
    (hm1 : MeasurableSet {S : Fin m → Z |
      ∀ Q : Measure H, IsProbabilityMeasure Q → stochasticRisk ℓ D Q ≤ LBound S Q})
    (hm2 : MeasurableSet {S : Fin m → Z |
      ∀ Q : Measure H, IsProbabilityMeasure Q → bBound S Q ≤ correctCondRisk ℓ D Q h})
    (hm3 : MeasurableSet {S : Fin m → Z |
      ∀ Q : Measure H, IsProbabilityMeasure Q → cBound S Q ≤ errorCondRisk ℓ D Q h})
    (h1 : ENNReal.ofReal (1 - δ₁) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ Q : Measure H, IsProbabilityMeasure Q → stochasticRisk ℓ D Q ≤ LBound S Q})
    (h2 : ENNReal.ofReal (1 - δ₂) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ Q : Measure H, IsProbabilityMeasure Q → bBound S Q ≤ correctCondRisk ℓ D Q h})
    (h3 : ENNReal.ofReal (1 - δ₃) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ Q : Measure H, IsProbabilityMeasure Q → cBound S Q ≤ errorCondRisk ℓ D Q h})
    (h4 : ∀ S (Q : Measure H), IsProbabilityMeasure Q → bBound S Q < cBound S Q) :
    ENNReal.ofReal (1 - (δ₁ + δ₂ + δ₃)) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ Q : Measure H, IsProbabilityMeasure Q →
        deterministicRisk ℓ D h ≤
          (LBound S Q - bBound S Q) / (cBound S Q - bBound S Q)} := by
  set μS := Measure.pi (fun _ : Fin m => D)
  set E₁ := {S : Fin m → Z | ∀ Q : Measure H, IsProbabilityMeasure Q →
    stochasticRisk ℓ D Q ≤ LBound S Q}
  set E₂ := {S : Fin m → Z | ∀ Q : Measure H, IsProbabilityMeasure Q →
    bBound S Q ≤ correctCondRisk ℓ D Q h}
  set E₃ := {S : Fin m → Z | ∀ Q : Measure H, IsProbabilityMeasure Q →
    cBound S Q ≤ errorCondRisk ℓ D Q h}
  have hcompl_le : ∀ {E : Set (Fin m → Z)} {δ : ℝ}, MeasurableSet E → δ ∈ Icc (0 : ℝ) 1 →
      ENNReal.ofReal (1 - δ) ≤ μS E → μS Eᶜ ≤ ENNReal.ofReal δ := by
    intro E δ hmE hδ hE
    rw [prob_compl_eq_one_sub hmE]
    have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ.2) hδ.1, sub_add_cancel, ENNReal.ofReal_one]
    exact tsub_le_iff_left.mpr (h1eq.trans_le (add_le_add_left hE _))
  have hc1 : μS E₁ᶜ ≤ ENNReal.ofReal δ₁ := hcompl_le hm1 hδ₁ h1
  have hc2 : μS E₂ᶜ ≤ ENNReal.ofReal δ₂ := hcompl_le hm2 hδ₂ h2
  have hc3 : μS E₃ᶜ ≤ ENNReal.ofReal δ₃ := hcompl_le hm3 hδ₃ h3
  have hinter_sub : E₁ ∩ E₂ ∩ E₃ ⊆ {S | ∀ Q : Measure H, IsProbabilityMeasure Q →
      deterministicRisk ℓ D h ≤
        (LBound S Q - bBound S Q) / (cBound S Q - bBound S Q)} := by
    intro S ⟨⟨hS1, hS2⟩, hS3⟩ Q hQ
    exact deterministicRisk_le_div_of_bounds hℓ hℓ01 D Q h hbin
      (hS1 Q hQ) (hS2 Q hQ) (hS3 Q hQ) (h4 S Q hQ)
  have hm_inter : MeasurableSet (E₁ ∩ E₂ ∩ E₃) := (hm1.inter hm2).inter hm3
  have hbad : μS (E₁ ∩ E₂ ∩ E₃)ᶜ ≤ ENNReal.ofReal (δ₁ + δ₂ + δ₃) := by
    have hcomp : (E₁ ∩ E₂ ∩ E₃)ᶜ = E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ := by
      rw [Set.compl_inter, Set.compl_inter]
    rw [hcomp]
    calc μS (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ)
        ≤ μS (E₁ᶜ ∪ E₂ᶜ) + μS E₃ᶜ := measure_union_le _ _
      _ ≤ (μS E₁ᶜ + μS E₂ᶜ) + μS E₃ᶜ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ + ENNReal.ofReal δ₃ :=
          add_le_add (add_le_add hc1 hc2) hc3
      _ = ENNReal.ofReal (δ₁ + δ₂ + δ₃) := by
          rw [← ENNReal.ofReal_add hδ₁.1 hδ₂.1,
            ← ENNReal.ofReal_add (add_nonneg hδ₁.1 hδ₂.1) hδ₃.1]
  refine le_trans ?_ (measure_mono hinter_sub)
  rcases le_or_gt (δ₁ + δ₂ + δ₃) 1 with hsum | hsum
  · have h1eq : (1 : ℝ≥0∞) =
        ENNReal.ofReal (1 - (δ₁ + δ₂ + δ₃)) + ENNReal.ofReal (δ₁ + δ₂ + δ₃) := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hsum) (by linarith [hδ₁.1, hδ₂.1, hδ₃.1]),
        sub_add_cancel, ENNReal.ofReal_one]
    have hmeas_eq : μS (E₁ ∩ E₂ ∩ E₃) + μS (E₁ ∩ E₂ ∩ E₃)ᶜ = 1 := by
      rw [measure_add_measure_compl hm_inter, measure_univ]
    have hle : ENNReal.ofReal (1 - (δ₁ + δ₂ + δ₃)) + μS (E₁ ∩ E₂ ∩ E₃)ᶜ ≤
        μS (E₁ ∩ E₂ ∩ E₃) + μS (E₁ ∩ E₂ ∩ E₃)ᶜ := by
      calc ENNReal.ofReal (1 - (δ₁ + δ₂ + δ₃)) + μS (E₁ ∩ E₂ ∩ E₃)ᶜ
          ≤ ENNReal.ofReal (1 - (δ₁ + δ₂ + δ₃)) + ENNReal.ofReal (δ₁ + δ₂ + δ₃) :=
            add_le_add le_rfl hbad
        _ = 1 := h1eq.symm
        _ = μS (E₁ ∩ E₂ ∩ E₃) + μS (E₁ ∩ E₂ ∩ E₃)ᶜ := hmeas_eq.symm
    exact ENNReal.le_of_add_le_add_right (measure_ne_top μS _) hle
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le

/-- **Corollary 2 (Triple bound, repaired `cor:triple`, `main.tex:348-363`)**: replacing the
typographic tautology `c̃_S^Q ≥ c̃_S^Q` at `main.tex:352` with the intended deterministic lower
bound `cBound S Q h ≤ c_D^Q(h)`, the S2D bound holds simultaneously for all `Q` and `h` with
probability at least `1 - δ`. -/
theorem triple_bound {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1)
    (hbin : ∀ h z, ℓ h z = 0 ∨ ℓ h z = 1)
    (D : Measure Z) [IsProbabilityMeasure D]
    {m : ℕ} {δ : ℝ}
    (LBound : (Fin m → Z) → Measure H → ℝ)
    (bBound cBound : (Fin m → Z) → Measure H → H → ℝ)
    (h1 : ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ Q : Measure H, IsProbabilityMeasure Q → stochasticRisk ℓ D Q ≤ LBound S Q})
    (h2 : ∀ S (Q : Measure H), IsProbabilityMeasure Q → ∀ h : H,
      bBound S Q h ≤ correctCondRisk ℓ D Q h ∧ cBound S Q h ≤ errorCondRisk ℓ D Q h)
    (h3 : ∀ S (Q : Measure H), IsProbabilityMeasure Q → ∀ h : H, bBound S Q h < cBound S Q h) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ (Q : Measure H), IsProbabilityMeasure Q → ∀ h : H,
        deterministicRisk ℓ D h ≤
          (LBound S Q - bBound S Q h) / (cBound S Q h - bBound S Q h)} := by
  refine h1.trans (measure_mono fun S hS Q hQ h => ?_)
  exact deterministicRisk_le_div_of_bounds hℓ hℓ01 D Q h (hbin h)
    (hS Q hQ) (h2 S Q hQ h).1 (h2 S Q hQ h).2 (h3 S Q hQ h)

/-- Counterexample to the literal typographic statement of Corollary 2 (`main.tex:352`), which
writes `c̃_S^Q ≥ c̃_S^Q` in place of `c_D^Q(h) ≥ c̃_S^Q`. On a fair-coin space `Z = Bool` with a
single hypothesis `H = Unit`, taking `LBound = 1/2`, `bBound = 0`, `cBound = 2`, and `δ = 1/2`
satisfies every literal hypothesis of `cor:triple`, yet the conclusion
`L_D(h) ≤ (LBound - bBound) / (cBound - bBound)` evaluates to `1/2 ≤ 1/4` and therefore fails
on every sample (probability `0 < 1/2`). -/
theorem triple_bound_literal_counterexample :
    ∃ (D : Measure Bool) (_ : IsProbabilityMeasure D)
      (ℓ : Unit → Bool → ℝ)
      (LBound : (Fin 1 → Bool) → Measure Unit → ℝ)
      (bBound cBound : (Fin 1 → Bool) → Measure Unit → Unit → ℝ)
      (δ : ℝ),
      δ ∈ Icc (0 : ℝ) 1 ∧
      Measurable (Function.uncurry ℓ) ∧
      (∀ h z, ℓ h z = 0 ∨ ℓ h z = 1) ∧
      ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin 1 => D)
        {S | ∀ Q : Measure Unit, IsProbabilityMeasure Q → stochasticRisk ℓ D Q ≤ LBound S Q} ∧
      (∀ S (Q : Measure Unit), IsProbabilityMeasure Q → ∀ h : Unit,
        bBound S Q h ≤ correctCondRisk ℓ D Q h ∧ cBound S Q h ≤ cBound S Q h) ∧
      (∀ S (Q : Measure Unit), IsProbabilityMeasure Q → ∀ h : Unit,
        bBound S Q h < cBound S Q h) ∧
      ¬ (ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin 1 => D)
        {S | ∀ Q : Measure Unit, IsProbabilityMeasure Q → ∀ h : Unit,
          deterministicRisk ℓ D h ≤
            (LBound S Q - bBound S Q h) / (cBound S Q h - bBound S Q h)}) := by
  let D : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hD : IsProbabilityMeasure D := ⟨by
    simp only [D, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1⟩
  let ℓ : Unit → Bool → ℝ := fun _ z => if z then 1 else 0
  have hℓ_meas : Measurable (Function.uncurry ℓ) := measurable_of_countable _
  have hbin : ∀ h z, ℓ h z = 0 ∨ ℓ h z = 1 := fun _ z => by cases z <;> simp [ℓ]
  have hrisk : deterministicRisk ℓ D () = 1 / 2 := by
    rw [deterministicRisk_eq_integral]
    have h1 : Integrable (ℓ ()) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (ℓ ()) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hDeq : D = (1 / 2 : ℝ≥0∞) • Measure.dirac false +
        (1 / 2 : ℝ≥0∞) • Measure.dirac true := rfl
    rw [hDeq, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ℓ]
  have hstoch : ∀ (Q : Measure Unit), IsProbabilityMeasure Q → stochasticRisk ℓ D Q = 1 / 2 := by
    intro Q hQ
    rw [stochasticRisk_eq_integral]
    simp only [hrisk, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hcorr_nonneg : ∀ (Q : Measure Unit), IsProbabilityMeasure Q →
      0 ≤ correctCondRisk ℓ D Q () := by
    intro Q hQ
    rw [correctCondRisk_eq_integral]
    refine integral_nonneg fun z => ?_
    rw [pointwiseStochasticRisk_eq_integral]
    exact integral_nonneg fun _ => by cases z <;> simp [ℓ]
  refine ⟨D, hD, ℓ, fun _ _ => 1 / 2, fun _ _ _ => 0, fun _ _ _ => 2, 1 / 2,
    by norm_num, hℓ_meas, hbin, ?_, ?_, fun _ _ _ _ => by norm_num, ?_⟩
  · have huniv : {S : Fin 1 → Bool | ∀ Q : Measure Unit, IsProbabilityMeasure Q →
        stochasticRisk ℓ D Q ≤ 1 / 2} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro Q hQ
      rw [hstoch Q hQ]
    rw [huniv, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  · intro _ Q hQ h
    exact ⟨hcorr_nonneg Q hQ, le_rfl⟩
  · have hempty : {S : Fin 1 → Bool | ∀ Q : Measure Unit, IsProbabilityMeasure Q → ∀ h : Unit,
        deterministicRisk ℓ D h ≤ ((1 / 2 : ℝ) - 0) / (2 - 0)} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨Measure.dirac (), inferInstance, (), ?_⟩
      rw [hrisk]
      norm_num
    rw [hempty, measure_empty, not_le]
    exact ENNReal.ofReal_pos.mpr (by norm_num)

end TripleBounds

end Papers.arxiv_2510_25569
