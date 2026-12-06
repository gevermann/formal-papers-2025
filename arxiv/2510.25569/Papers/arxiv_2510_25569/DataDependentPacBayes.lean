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

public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2510_25569.PacBayes
import CslibFrontier.MachineLearning.PACBayes.Basic
import CslibFrontier.Probability.ChangeOfMeasure
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data-Dependent Cross-Bounding PAC-Bayes-kl Theorem

This module formalizes Theorem 3 (`theo:data-dependent_kl`, `main.tex:815-823`, citing
Zantedeschi et al. 2021) of Benjamin Leblanc and Pascal Germain, *"A Framework for Bounding
Deterministic Risk with PAC-Bayes: Applications to Majority Votes"* (`arXiv:2510.25569`),
together with sharp repairs and compiling counterexamples to the three discrepancies in the
printed statement at `main.tex:820-821`.

## Main results

* `sampleFirst`, `sampleSecond`: the two disjoint sample splits `S_{≤ j}` and `S_{> j}`.
* `dataDependent_pacBayes_kl_general`: repaired Theorem 3 for arbitrary `α ∈ [0, 1]` with
  data-independent priors `P₁, P₂`, with exact coefficients `c₁ = α / (m - j)`,
  `c₂ = (1 - α) / j`, and `max c₁ c₂ · log(1 / δ)`.
* `dataDependent_pacBayes_kl_proportional`: proportional-weight specialization `α = (m - j) / m`,
  recovering the exact `4√(j(m - j)) / δ` constant and `1 / m` normalization for fixed priors.
* `dataDependent_pacBayes_kl_cross`: repaired Theorem 3 for genuinely data-dependent split priors
  modeled as Markov kernels `P₁ : Kernel (Fin j → Z) H₁` and `P₂ : Kernel (Fin (m - j) → Z) H₂`,
  proved via Young's inequality (`ENNReal.young_inequality`) with `(c₁ + c₂) log(1 / δ)` and zero
  extra measurability assumptions.
* `dataDependent_pacBayes_kl_cross_proportional`: specialization of
  `dataDependent_pacBayes_kl_cross` to `α = (m - j) / m`, giving
  `log(4√(j(m - j)) / δ²) / m`.
* `dataDependent_pacBayes_kl_literal_counterexample_denom`,
  `dataDependent_pacBayes_kl_literal_counterexample_swapped_kl`,
  `dataDependent_pacBayes_kl_literal_counterexample_data_dep`: compiling counterexamples refuting
  the literal formula at `main.tex:820-821` on (1) unbalanced splits (`1/m` log denominator),
  (2) balanced splits (`α / (1 - α)` KL weight swap), and (3) balanced proportional splits with
  data-dependent priors (`1/δ` vs. `1/δ²`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Set Real Filter
open Cslib.Probability Cslib.MachineLearning.PACBayes
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2510_25569

section CrossBoundingPACBayes

variable {H₁ H₂ Z : Type*} [MeasurableSpace H₁] [MeasurableSpace H₂] [MeasurableSpace Z]

/-- First `j` examples `S_{≤ j}` of a sample `S : Fin m → Z` (`main.tex:815`). -/
@[nolint defsWithUnderscore]
def sampleFirst {m j : ℕ} (hj : j ≤ m) (S : Fin m → Z) : Fin j → Z :=
  fun i => S ⟨i.1, lt_of_lt_of_le i.2 hj⟩

/-- Remaining `m - j` examples `S_{> j}` of a sample `S : Fin m → Z` (`main.tex:815`). -/
@[nolint defsWithUnderscore]
def sampleSecond {m j : ℕ} (hj : j ≤ m) (S : Fin m → Z) : Fin (m - j) → Z :=
  fun i => S ⟨j + i.1, by omega⟩

omit [MeasurableSpace Z] in
/-- Equation lemma for `sampleFirst`. -/
theorem sampleFirst_apply {m j : ℕ} (hj : j ≤ m) (S : Fin m → Z) (i : Fin j) :
    sampleFirst hj S i = S ⟨i.1, lt_of_lt_of_le i.2 hj⟩ := by
  rw [sampleFirst]

omit [MeasurableSpace Z] in
/-- Equation lemma for `sampleSecond`. -/
theorem sampleSecond_apply {m j : ℕ} (hj : j ≤ m) (S : Fin m → Z) (i : Fin (m - j)) :
    sampleSecond hj S i = S ⟨j + i.1, by omega⟩ := by
  rw [sampleSecond]

/-- The split map `S ↦ (S_{≤ j}, S_{> j})` preserves the product measure `D^m → D^j ⊗ D^{m-j}`. -/
private theorem measurePreserving_sampleSplit {D : Measure Z} [IsProbabilityMeasure D]
    {m j : ℕ} (hj : j ≤ m) :
    MeasurePreserving (fun S : Fin m → Z => (sampleFirst hj S, sampleSecond hj S))
      (Measure.pi fun _ : Fin m => D)
      ((Measure.pi fun _ : Fin j => D).prod (Measure.pi fun _ : Fin (m - j) => D)) := by
  let eIdx : Fin j ⊕ Fin (m - j) ≃ Fin m :=
    { toFun := Sum.elim (fun i => ⟨i.1, lt_of_lt_of_le i.2 hj⟩)
        (fun i => ⟨j + i.1, by omega⟩)
      invFun := fun k => if h : k.1 < j then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - j, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.2]
        | inr i =>
          have hnot : ¬ (j + i.1 < j) := by omega
          simp [hnot]
      right_inv := fun k => by
        by_cases h : k.1 < j
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext
          simp only [Nat.add_sub_cancel' (le_of_not_gt h)] }
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin m => Z) eIdx).symm
      (Measure.pi fun _ : Fin m => D) (Measure.pi fun _ : Fin j ⊕ Fin (m - j) => D) :=
    (measurePreserving_piCongrLeft (fun _ : Fin m => D) eIdx).symm
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin j ⊕ Fin (m - j) => Z)
    (fun _ => D)
  have hcomp := h2.comp h1
  convert hcomp using 1
  ext S <;> rfl

/-- Joint convexity of `binaryKL`: for `(q₁, p₁)` and `(q₂, p₂)` in `[0, 1]²` with boundary
compatibility and `α ∈ [0, 1]`, `binaryKL (α q₁ + (1 - α) q₂) (α p₁ + (1 - α) p₂) ≤
α binaryKL q₁ p₁ + (1 - α) binaryKL q₂ p₂`. -/
private theorem binaryKL_convex_comb_le {q₁ p₁ q₂ p₂ α : ℝ}
    (hq₁ : q₁ ∈ Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1)
    (h0₁ : p₁ = 0 → q₁ = 0) (h1₁ : p₁ = 1 → q₁ = 1)
    (h0₂ : p₂ = 0 → q₂ = 0) (h1₂ : p₂ = 1 → q₂ = 1)
    (hα : α ∈ Icc (0 : ℝ) 1) :
    binaryKL (α * q₁ + (1 - α) * q₂) (α * p₁ + (1 - α) * p₂) ≤
      α * binaryKL q₁ p₁ + (1 - α) * binaryKL q₂ p₂ := by
  let μ : Measure Bool := ENNReal.ofReal α • Measure.dirac true +
    ENNReal.ofReal (1 - α) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add hα.1 (sub_nonneg.mpr hα.2), add_sub_cancel, ENNReal.ofReal_one]⟩
  let qf : Bool → ℝ := fun b => if b then q₁ else q₂
  let pf : Bool → ℝ := fun b => if b then p₁ else p₂
  have hint_bool : ∀ g : Bool → ℝ, Integrable g μ ∧
      ∫ b, g b ∂μ = α * g true + (1 - α) * g false := fun g => by
    have hi1 : Integrable g (ENNReal.ofReal α • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable g (ENNReal.ofReal (1 - α) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨hi1.add_measure hi2, ?_⟩
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2), smul_eq_mul, smul_eq_mul]
  have hj := binaryKL_integral_le_integral (μ := μ)
    (fun b => by cases b; exacts [hq₂, hq₁])
    (fun b => by cases b; exacts [hp₂, hp₁])
    (fun b => by cases b; exacts [h0₂, h0₁])
    (fun b => by cases b; exacts [h1₂, h1₁])
    (measurable_of_countable qf).aemeasurable
    (measurable_of_countable pf).aemeasurable
    (hint_bool fun b => binaryKL (qf b) (pf b)).1
  simpa only [(hint_bool qf).2, (hint_bool pf).2,
    (hint_bool fun b => binaryKL (qf b) (pf b)).2, qf, pf, ite_true,
    Bool.false_eq_true, ite_false] using hj

/-- Shared boundary-preservation helper for integrated risks under `Q ≪ P`. -/
private theorem boundary_integrated_risk {H' : Type*} [MeasurableSpace H'] {D : Measure Z}
    [IsProbabilityMeasure D] {ℓ' : H' → Z → ℝ}
    (hℓ' : Measurable (Function.uncurry ℓ')) (hℓ'01 : ∀ h z, ℓ' h z ∈ Icc (0 : ℝ) 1)
    {k : ℕ} (S' : Fin k → Z) {P' Q' : Measure H'}
    [IsProbabilityMeasure Q'] (hQP' : klDiv Q' P' ≠ ⊤)
    (hS' : ∀ᵐ h ∂P', (deterministicRisk ℓ' D h = 0 → empiricalRisk ℓ' S' h = 0) ∧
      (deterministicRisk ℓ' D h = 1 → empiricalRisk ℓ' S' h = 1)) :
    (stochasticRisk ℓ' D Q' = 0 → ∫ h, empiricalRisk ℓ' S' h ∂Q' = 0) ∧
    (stochasticRisk ℓ' D Q' = 1 → ∫ h, empiricalRisk ℓ' S' h ∂Q' = 1) := by
  have hac' : Q' ≪ P' := (klDiv_ne_top_iff.1 hQP').1
  have htr_i := integrable_trueRisk_of_measurable (D := D) hℓ' hℓ'01 Q'
  constructor
  · intro h0
    rw [stochasticRisk_eq_integral] at h0
    have hae0 : ∀ᵐ h ∂Q', deterministicRisk ℓ' D h = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun h =>
        (Cslib.MachineLearning.trueRisk_mem_Icc ℓ' D (hℓ'01 h)).1) htr_i).1 h0
    have hae_e : ∀ᵐ h ∂Q', empiricalRisk ℓ' S' h = 0 := by
      filter_upwards [hae0, hac'.ae_le hS'] with h hh hbd; exact hbd.1 hh
    rw [integral_congr_ae hae_e, integral_zero]
  · intro h1
    rw [stochasticRisk_eq_integral] at h1
    have hae1 : ∀ᵐ h ∂Q', deterministicRisk ℓ' D h = 1 :=
      ((integral_eq_zero_iff_of_nonneg (fun h =>
        sub_nonneg.2 (Cslib.MachineLearning.trueRisk_mem_Icc ℓ' D (hℓ'01 h)).2)
        ((integrable_const 1).sub htr_i)).1
        (by simp [integral_sub (integrable_const 1) htr_i, h1])).mono
        fun _ hh => (sub_eq_zero.1 hh).symm
    have hae_e : ∀ᵐ h ∂Q', empiricalRisk ℓ' S' h = 1 := by
      filter_upwards [hae1, hac'.ae_le hS'] with h hh hbd; exact hbd.2 hh
    rw [integral_congr_ae hae_e]
    simp

/-- Exact boundary-tight change-of-measure step at `B = X.toReal` (taking `ε → 0⁺`). -/
private theorem changeOfMeasure_binaryKL_exact {H' : Type*} [MeasurableSpace H']
    {D : Measure Z} [IsProbabilityMeasure D] {ℓ' : H' → Z → ℝ}
    (hℓ' : Measurable (Function.uncurry ℓ')) (hℓ'01 : ∀ h z, ℓ' h z ∈ Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) (S' : Fin k → Z) {P' Q' : Measure H'}
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] (hQP' : klDiv Q' P' ≠ ⊤)
    (hS' : ∀ᵐ h ∂P', (deterministicRisk ℓ' D h = 0 → empiricalRisk ℓ' S' h = 0) ∧
      (deterministicRisk ℓ' D h = 1 → empiricalRisk ℓ' S' h = 1))
    (hX_ne_top : ∫⁻ h, ENNReal.ofReal (Real.exp ((k : ℝ) *
      binaryKL (empiricalRisk ℓ' S' h) (deterministicRisk ℓ' D h))) ∂P' ≠ ⊤) :
    (k : ℝ) * binaryKL (∫ h, empiricalRisk ℓ' S' h ∂Q') (stochasticRisk ℓ' D Q') ≤
      (klDiv Q' P').toReal + Real.log (∫⁻ h, ENNReal.ofReal (Real.exp ((k : ℝ) *
        binaryKL (empiricalRisk ℓ' S' h) (deterministicRisk ℓ' D h))) ∂P').toReal := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have htr_m : Measurable (deterministicRisk ℓ' D) := measurable_trueRisk_of_measurable hℓ' hℓ'01
  set X : ℝ≥0∞ := ∫⁻ h, ENNReal.ofReal (Real.exp ((k : ℝ) *
    binaryKL (empiricalRisk ℓ' S' h) (deterministicRisk ℓ' D h))) ∂P'
  have hX_ge1 : (1 : ℝ≥0∞) ≤ X := by
    calc (1 : ℝ≥0∞) = ∫⁻ _h, (1 : ℝ≥0∞) ∂P' := by simp
      _ ≤ X := lintegral_mono fun h => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hkR.le
            (binaryKL_nonneg (Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ' _ (hℓ'01 h))
              (Cslib.MachineLearning.trueRisk_mem_Icc ℓ' D (hℓ'01 h)))))
  have hX_pos : 0 < X.toReal :=
    ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hX_ge1)) hX_ne_top
  have hle_eps : ∀ ε > 0,
      (k : ℝ) * binaryKL (∫ h, empiricalRisk ℓ' S' h ∂Q') (stochasticRisk ℓ' D Q') ≤
        (klDiv Q' P').toReal + Real.log (X.toReal + ε) := by
    intro ε hε
    have hlt_eps : X < ENNReal.ofReal (X.toReal + ε) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hX_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    have hcm := changeOfMeasure_binaryKL_step hQP'
      (fun h => Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ' _ (hℓ'01 h))
      (fun h => Cslib.MachineLearning.trueRisk_mem_Icc ℓ' D (hℓ'01 h))
      (measurable_empiricalRisk_arg hℓ' S') htr_m
      (hS'.mono fun _ hx => hx.1) (hS'.mono fun _ hx => hx.2) hkR hlt_eps
    rwa [stochasticRisk_eq_integral]
  have htend : Tendsto (fun ε : ℝ => (klDiv Q' P').toReal + Real.log (X.toReal + ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((klDiv Q' P').toReal + Real.log X.toReal)) := by
    have h1 : Tendsto (fun ε : ℝ => X.toReal + ε) (nhdsWithin 0 (Ioi 0)) (𝓝 (X.toReal + 0)) :=
      tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [add_zero] at h1
    exact tendsto_const_nhds.add ((Real.continuousAt_log hX_pos.ne').tendsto.comp h1)
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => hle_eps ε hε)

/-- Concave power inequality `∫⁻ X ^ r ≤ B ^ r` for `r ∈ [0, 1]` via Hölder. -/
private theorem lintegral_rpow_le_of_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → ℝ≥0∞} {r B : ℝ} (hXm : Measurable X)
    (hr : r ∈ Icc (0 : ℝ) 1) (hB : 0 < B) (hEX : ∫⁻ ω, X ω ∂ν ≤ ENNReal.ofReal B) :
    ∫⁻ ω, (X ω) ^ r ∂ν ≤ ENNReal.ofReal (B ^ r) := by
  rcases hr.1.eq_or_lt with rfl | hrpos
  · simp
  rcases hr.2.eq_or_lt with rfl | hrlt
  · simpa using hEX
  have hp : 1 < r⁻¹ := (one_lt_inv₀ hrpos).2 hrlt
  have hconj : Real.HolderConjugate r⁻¹ (1 - r)⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨hp, by simp⟩
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (hXm.pow_const r).aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, one_div, ENNReal.one_rpow, lintegral_const, measure_univ,
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hrpos.ne', ENNReal.rpow_one, inv_inv] at hhold
  exact hhold.trans ((ENNReal.rpow_le_rpow hEX hrpos.le).trans_eq
    (ENNReal.ofReal_rpow_of_pos hB))

/-- Integrated empirical risk lies in `[0, 1]`. -/
private theorem integral_empiricalRisk_mem_Icc {H' : Type*} [MeasurableSpace H']
    {ℓ' : H' → Z → ℝ} (hℓ' : Measurable (Function.uncurry ℓ'))
    (hℓ'01 : ∀ h z, ℓ' h z ∈ Icc (0 : ℝ) 1) {k : ℕ} (S' : Fin k → Z)
    (Q' : Measure H') [IsProbabilityMeasure Q'] :
    ∫ h, empiricalRisk ℓ' S' h ∂Q' ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun h =>
    (Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ' _ (hℓ'01 h)).1, ?_⟩
  have hi := integrable_empiricalRisk_of_measurable hℓ' hℓ'01 S' Q'
  calc ∫ h, empiricalRisk ℓ' S' h ∂Q' ≤ ∫ _h, (1 : ℝ) ∂Q' :=
        integral_mono hi (integrable_const 1) fun h =>
          (Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ' _ (hℓ'01 h)).2
    _ = 1 := by simp

/-- Stochastic risk lies in `[0, 1]`. -/
private theorem stochasticRisk_mem_Icc {H' : Type*} [MeasurableSpace H']
    {D : Measure Z} [IsProbabilityMeasure D] {ℓ' : H' → Z → ℝ}
    (hℓ' : Measurable (Function.uncurry ℓ')) (hℓ'01 : ∀ h z, ℓ' h z ∈ Icc (0 : ℝ) 1)
    (Q' : Measure H') [IsProbabilityMeasure Q'] :
    stochasticRisk ℓ' D Q' ∈ Icc (0 : ℝ) 1 := by
  rw [stochasticRisk_eq_integral]
  refine ⟨integral_nonneg fun h => (Cslib.MachineLearning.trueRisk_mem_Icc ℓ' D (hℓ'01 h)).1, ?_⟩
  have hi := integrable_trueRisk_of_measurable (D := D) hℓ' hℓ'01 Q'
  calc ∫ h, deterministicRisk ℓ' D h ∂Q' ≤ ∫ _h, (1 : ℝ) ∂Q' :=
        integral_mono hi (integrable_const 1) fun h =>
          (Cslib.MachineLearning.trueRisk_mem_Icc ℓ' D (hℓ'01 h)).2
    _ = 1 := by simp

/-- Kernel–Tonelli a.e. boundary preservation: for `(μ₁ ⊗ D^k)`-a.e. `(S₁, S₂)` and `(P S₁)`-a.e.
`h`, `L_D(h) = 0 → L_{S₂}(h) = 0` and `L_D(h) = 1 → L_{S₂}(h) = 1`. -/
private theorem ae_kernel_boundary {H' Ω₁ : Type*} [MeasurableSpace H'] [MeasurableSpace Ω₁]
    {D : Measure Z} [IsProbabilityMeasure D] {ℓ' : H' → Z → ℝ}
    (hℓ' : Measurable (Function.uncurry ℓ')) (hℓ'01 : ∀ h z, ℓ' h z ∈ Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) (μ₁ : Measure Ω₁)
    (P : Kernel Ω₁ H') [IsSFiniteKernel P] :
    ∀ᵐ p ∂(μ₁.prod (Measure.pi fun _ : Fin k => D)), ∀ᵐ h ∂(P p.1),
      (deterministicRisk ℓ' D h = 0 → empiricalRisk ℓ' p.2 h = 0) ∧
        (deterministicRisk ℓ' D h = 1 → empiricalRisk ℓ' p.2 h = 1) := by
  have htr_m : Measurable (deterministicRisk ℓ' D) := measurable_trueRisk_of_measurable hℓ' hℓ'01
  let B_bd : Set ((Fin k → Z) × H') :=
    {q | (deterministicRisk ℓ' D q.2 = 0 ∧ empiricalRisk ℓ' q.1 q.2 ≠ 0) ∨
      (deterministicRisk ℓ' D q.2 = 1 ∧ empiricalRisk ℓ' q.1 q.2 ≠ 1)}
  have hBm : MeasurableSet B_bd :=
    ((htr_m.comp measurable_snd <| measurableSet_singleton 0).inter
      (measurable_empiricalRisk_prod hℓ' k <| measurableSet_singleton 0).compl).union
    ((htr_m.comp measurable_snd <| measurableSet_singleton 1).inter
      (measurable_empiricalRisk_prod hℓ' k <| measurableSet_singleton 1).compl)
  let χ : (Ω₁ × (Fin k → Z)) × H' → ℝ≥0∞ :=
    fun q => B_bd.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.2, q.2)
  have hχ_m : Measurable χ :=
    (measurable_const.indicator hBm).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let κ : Kernel (Ω₁ × (Fin k → Z)) H' := P.comap Prod.fst measurable_fst
  have hg_m : Measurable fun p : Ω₁ × (Fin k → Z) => ∫⁻ h, χ (p, h) ∂(P p.1) := by
    have h := hχ_m.lintegral_kernel_prod_right' (κ := κ)
    simpa only [κ, Kernel.comap_apply] using h
  have hzero_int : ∫⁻ p, (∫⁻ h, χ (p, h) ∂(P p.1))
      ∂(μ₁.prod (Measure.pi fun _ : Fin k => D)) = 0 := by
    rw [lintegral_prod _ hg_m.aemeasurable]
    refine (lintegral_eq_zero_iff hg_m.lintegral_prod_right).mpr (ae_of_all _ fun S₁ => ?_)
    have hslice_m : Measurable (Function.uncurry fun (S₂ : Fin k → Z) (h : H') =>
        χ ((S₁, S₂), h)) :=
      hχ_m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    dsimp only
    rw [lintegral_lintegral_swap hslice_m.aemeasurable]
    refine (lintegral_eq_zero_iff hslice_m.lintegral_prod_left).mpr (ae_of_all _ fun h => ?_)
    have hℓi : Measurable (ℓ' h) := hℓ'.comp (measurable_const.prodMk measurable_id)
    have hae_h := ae_empiricalRisk_boundary_single (D := D) hℓi (hℓ'01 h) hk
    refine (lintegral_eq_zero_iff
      (hslice_m.comp (measurable_id.prodMk measurable_const))).mpr ?_
    filter_upwards [hae_h] with S₂ ⟨h0, h1⟩
    have hnot : (S₂, h) ∉ B_bd := by
      simp only [B_bd, Set.mem_ofPred_eq, not_or, not_and, not_not]; exact ⟨h0, h1⟩
    simp [χ, Set.indicator_of_notMem hnot]
  filter_upwards [(lintegral_eq_zero_iff hg_m).1 hzero_int] with p hp
  have hzero_h : ∀ᵐ h ∂(P p.1), χ (p, h) = 0 :=
    (lintegral_eq_zero_iff (hχ_m.comp (measurable_const.prodMk measurable_id))).1 hp
  filter_upwards [hzero_h] with h hh
  have hnot : (p.2, h) ∉ B_bd := fun hmem => by simp [χ, Set.indicator_of_mem hmem] at hh
  simp only [B_bd, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
  exact hnot

/-- **Theorem 3 (repaired general `α ∈ [0, 1]`, fixed priors, `theo:data-dependent_kl`,
`main.tex:817-823`)**: corrects both the swapped `α / (1 - α)` KL weights and the log-term
scaling in `main.tex:821`. Setting `c₁ = α / (m - j)`, `c₂ = (1 - α) / j`, and `M = max c₁ c₂`,
with probability at least `1 - δ` over `S ∼ D^m`, for all `Q₁, Q₂` simultaneously:
`kl(α 𝔼_{Q₁} L_{S_{>j}} + (1 - α) 𝔼_{Q₂} L_{S_{≤j}} ‖ α 𝔼_{Q₁} L_D + (1 - α) 𝔼_{Q₂} L_D) ≤
c₁ KL(Q₁ ‖ P₁) + c₂ KL(Q₂ ‖ P₂) + c₁ log(2√(m - j)) + c₂ log(2√j) + M log(1 / δ)`. -/
theorem dataDependent_pacBayes_kl_general {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ₁ : H₁ → Z → ℝ} {ℓ₂ : H₂ → Z → ℝ}
    (hℓ₁ : Measurable (Function.uncurry ℓ₁)) (hℓ₂ : Measurable (Function.uncurry ℓ₂))
    (hℓ₁01 : ∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) (hℓ₂01 : ∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    (P₁ : Measure H₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure H₂) [IsProbabilityMeasure P₂]
    {δ α : ℝ} (hδ : 0 < δ) (hα : α ∈ Icc (0 : ℝ) 1) :
    let c₁ : ℝ := α / (m - j : ℕ)
    let c₂ : ℝ := (1 - α) / j
    let M : ℝ := max c₁ c₂
    Measure.pi (fun _ : Fin m => D) {S | ∃ (Q₁ : Measure H₁) (Q₂ : Measure H₂),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      klDiv Q₁ P₁ ≠ ⊤ ∧ klDiv Q₂ P₂ ≠ ⊤ ∧
      c₁ * (klDiv Q₁ P₁).toReal + c₂ * (klDiv Q₂ P₂).toReal +
        c₁ * Real.log (2 * √((m - j : ℕ) : ℝ)) + c₂ * Real.log (2 * √(j : ℝ)) +
        M * Real.log (1 / δ) <
        binaryKL
          (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁) +
            (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂))
          (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂)} ≤
      ENNReal.ofReal δ := by
  intro c₁ c₂ M
  have hmj : 0 < m - j := Nat.sub_pos_of_lt hjm
  have hjR : (0 : ℝ) < j := Nat.cast_pos.2 hj0
  have hmjR : (0 : ℝ) < (m - j : ℕ) := Nat.cast_pos.2 hmj
  have hc₁_nn : 0 ≤ c₁ := div_nonneg hα.1 hmjR.le
  have hc₂_nn : 0 ≤ c₂ := div_nonneg (sub_nonneg.mpr hα.2) hjR.le
  have hM_pos : 0 < M := by
    rcases le_or_gt α (1 / 2) with h | h
    · exact lt_of_lt_of_le (div_pos (by linarith) hjR) (le_max_right c₁ c₂)
    · exact lt_of_lt_of_le (div_pos (by linarith) hmjR) (le_max_left c₁ c₂)
  set r₁ : ℝ := c₁ / M
  set r₂ : ℝ := c₂ / M
  have hr₁ : r₁ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hc₁_nn hM_pos.le,
    (div_le_one hM_pos).mpr (le_max_left c₁ c₂)⟩
  have hr₂ : r₂ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hc₂_nn hM_pos.le,
    (div_le_one hM_pos).mpr (le_max_right c₁ c₂)⟩
  set B₁ : ℝ := 2 * √((m - j : ℕ) : ℝ)
  set B₂ : ℝ := 2 * √(j : ℝ)
  have hB₁_pos : 0 < B₁ := by positivity
  have hB₂_pos : 0 < B₂ := by positivity
  set μ₁ := Measure.pi (fun _ : Fin j => D)
  set μ₂ := Measure.pi (fun _ : Fin (m - j) => D)
  have htr₁_m : Measurable (deterministicRisk ℓ₁ D) := measurable_trueRisk_of_measurable hℓ₁ hℓ₁01
  have htr₂_m : Measurable (deterministicRisk ℓ₂ D) := measurable_trueRisk_of_measurable hℓ₂ hℓ₂01
  set X₁ : (Fin (m - j) → Z) → ℝ≥0∞ := fun S₂ =>
    ∫⁻ h, ENNReal.ofReal (Real.exp (((m - j : ℕ) : ℝ) *
      binaryKL (empiricalRisk ℓ₁ S₂ h) (deterministicRisk ℓ₁ D h))) ∂P₁
  set X₂ : (Fin j → Z) → ℝ≥0∞ := fun S₁ =>
    ∫⁻ h, ENNReal.ofReal (Real.exp ((j : ℝ) *
      binaryKL (empiricalRisk ℓ₂ S₁ h) (deterministicRisk ℓ₂ D h))) ∂P₂
  have hX₁_m : Measurable X₁ :=
    ((measurable_const.mul (measurable_binaryKL_comp (measurable_empiricalRisk_prod hℓ₁ (m - j))
      (htr₁_m.comp measurable_snd))).exp.ennreal_ofReal).lintegral_prod_right
  have hX₂_m : Measurable X₂ :=
    ((measurable_const.mul (measurable_binaryKL_comp (measurable_empiricalRisk_prod hℓ₂ j)
      (htr₂_m.comp measurable_snd))).exp.ennreal_ofReal).lintegral_prod_right
  have hEX₁ : ∫⁻ S₂, X₁ S₂ ∂μ₂ ≤ ENNReal.ofReal B₁ := by
    have hFm : Measurable (Function.uncurry fun (S₂ : Fin (m - j) → Z) (h : H₁) =>
        ENNReal.ofReal (Real.exp (((m - j : ℕ) : ℝ) *
          binaryKL (empiricalRisk ℓ₁ S₂ h) (deterministicRisk ℓ₁ D h)))) :=
      (measurable_const.mul (measurable_binaryKL_comp (measurable_empiricalRisk_prod hℓ₁ (m - j))
        (htr₁_m.comp measurable_snd))).exp.ennreal_ofReal
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    calc ∫⁻ h, ∫⁻ S₂, ENNReal.ofReal (Real.exp (((m - j : ℕ) : ℝ) *
            binaryKL (empiricalRisk ℓ₁ S₂ h) (deterministicRisk ℓ₁ D h))) ∂μ₂ ∂P₁
        ≤ ∫⁻ _h, ENNReal.ofReal B₁ ∂P₁ := lintegral_mono fun h => by
            have hℓi : Measurable (ℓ₁ h) := hℓ₁.comp (measurable_const.prodMk measurable_id)
            have hh := lintegral_exp_mul_binaryKL_sum_div_le_two_sqrt (ι := Fin (m - j)) (μ := D)
              (by simpa using hmj) hℓi (hℓ₁01 h)
            simp only [Fintype.card_fin] at hh
            simpa only [B₁, empiricalRisk_eq_sum_div, deterministicRisk_eq_integral] using hh
      _ = ENNReal.ofReal B₁ := by simp
  have hEX₂ : ∫⁻ S₁, X₂ S₁ ∂μ₁ ≤ ENNReal.ofReal B₂ := by
    have hFm : Measurable (Function.uncurry fun (S₁ : Fin j → Z) (h : H₂) =>
        ENNReal.ofReal (Real.exp ((j : ℝ) *
          binaryKL (empiricalRisk ℓ₂ S₁ h) (deterministicRisk ℓ₂ D h)))) :=
      (measurable_const.mul (measurable_binaryKL_comp (measurable_empiricalRisk_prod hℓ₂ j)
        (htr₂_m.comp measurable_snd))).exp.ennreal_ofReal
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    calc ∫⁻ h, ∫⁻ S₁, ENNReal.ofReal (Real.exp ((j : ℝ) *
            binaryKL (empiricalRisk ℓ₂ S₁ h) (deterministicRisk ℓ₂ D h))) ∂μ₁ ∂P₂
        ≤ ∫⁻ _h, ENNReal.ofReal B₂ ∂P₂ := lintegral_mono fun h => by
            have hℓi : Measurable (ℓ₂ h) := hℓ₂.comp (measurable_const.prodMk measurable_id)
            have hh := lintegral_exp_mul_binaryKL_sum_div_le_two_sqrt (ι := Fin j) (μ := D)
              (by simpa using hj0) hℓi (hℓ₂01 h)
            simp only [Fintype.card_fin] at hh
            simpa only [B₂, empiricalRisk_eq_sum_div, deterministicRisk_eq_integral] using hh
      _ = ENNReal.ofReal B₂ := by simp
  have hY_bound : ∫⁻ S, (X₁ (sampleSecond hjm.le S)) ^ r₁ * (X₂ (sampleFirst hjm.le S)) ^ r₂
      ∂Measure.pi (fun _ : Fin m => D) ≤ ENNReal.ofReal (B₁ ^ r₁ * B₂ ^ r₂) := by
    have hmp := measurePreserving_sampleSplit (D := D) hjm.le
    have hg_meas : Measurable (fun p : (Fin j → Z) × (Fin (m - j) → Z) =>
        (X₁ p.2) ^ r₁ * (X₂ p.1) ^ r₂) :=
      ((hX₁_m.comp measurable_snd).pow_const r₁).mul ((hX₂_m.comp measurable_fst).pow_const r₂)
    change ∫⁻ S, (fun p : (Fin j → Z) × (Fin (m - j) → Z) =>
      (X₁ p.2) ^ r₁ * (X₂ p.1) ^ r₂) (sampleFirst hjm.le S, sampleSecond hjm.le S)
      ∂Measure.pi (fun _ : Fin m => D) ≤ ENNReal.ofReal (B₁ ^ r₁ * B₂ ^ r₂)
    rw [hmp.lintegral_comp hg_meas, lintegral_prod _ hg_meas.aemeasurable]
    simp_rw [lintegral_mul_const _ (hX₁_m.pow_const r₁), lintegral_const_mul _ (hX₂_m.pow_const r₂)]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB₁_pos.le r₁)]
    exact mul_le_mul' (lintegral_rpow_le_of_le hX₁_m hr₁ hB₁_pos hEX₁)
      (lintegral_rpow_le_of_le hX₂_m hr₂ hB₂_pos hEX₂)
  set T : ℝ := B₁ ^ r₁ * B₂ ^ r₂ / δ
  have hT_pos : 0 < T := by positivity
  have hY_m : Measurable (fun S : Fin m → Z =>
      (X₁ (sampleSecond hjm.le S)) ^ r₁ * (X₂ (sampleFirst hjm.le S)) ^ r₂) :=
    ((hX₁_m.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).pow_const r₁).mul
      ((hX₂_m.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).pow_const r₂)
  have hmarkov : Measure.pi (fun _ : Fin m => D)
      {S | ENNReal.ofReal T ≤
        (X₁ (sampleSecond hjm.le S)) ^ r₁ * (X₂ (sampleFirst hjm.le S)) ^ r₂} ≤
      ENNReal.ofReal δ := by
    refine (meas_ge_le_lintegral_div hY_m.aemeasurable (ENNReal.ofReal_pos.2 hT_pos).ne'
      ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hY_bound _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos hT_pos]
    congr 1
    simp only [T]
    field_simp
  have hmp := measurePreserving_sampleSplit (D := D) hjm.le
  have hae₁ : ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D), ∀ᵐ h ∂P₁,
      (deterministicRisk ℓ₁ D h = 0 → empiricalRisk ℓ₁ (sampleSecond hjm.le S) h = 0) ∧
        (deterministicRisk ℓ₁ D h = 1 → empiricalRisk ℓ₁ (sampleSecond hjm.le S) h = 1) :=
    (Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving).ae
      (ae_prior_boundary_empiricalRisk hℓ₁ hℓ₁01 hmj P₁)
  have hae₂ : ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D), ∀ᵐ h ∂P₂,
      (deterministicRisk ℓ₂ D h = 0 → empiricalRisk ℓ₂ (sampleFirst hjm.le S) h = 0) ∧
        (deterministicRisk ℓ₂ D h = 1 → empiricalRisk ℓ₂ (sampleFirst hjm.le S) h = 1) :=
    (Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving).ae
      (ae_prior_boundary_empiricalRisk hℓ₂ hℓ₂01 hj0 P₂)
  refine le_trans (measure_mono_ae ?_) hmarkov
  filter_upwards [hae₁, hae₂] with S hS₁ hS₂ hbad
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, hlt⟩ := hbad
  by_contra hnot
  rw [not_le] at hnot
  have hX₁_ge1 : (1 : ℝ≥0∞) ≤ X₁ (sampleSecond hjm.le S) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _h, (1 : ℝ≥0∞) ∂P₁ := by simp
      _ ≤ X₁ (sampleSecond hjm.le S) := lintegral_mono fun h => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hmjR.le
            (binaryKL_nonneg (Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ₁ _ (hℓ₁01 h))
              (Cslib.MachineLearning.trueRisk_mem_Icc ℓ₁ D (hℓ₁01 h)))))
  have hX₂_ge1 : (1 : ℝ≥0∞) ≤ X₂ (sampleFirst hjm.le S) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _h, (1 : ℝ≥0∞) ∂P₂ := by simp
      _ ≤ X₂ (sampleFirst hjm.le S) := lintegral_mono fun h => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hjR.le
            (binaryKL_nonneg (Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ₂ _ (hℓ₂01 h))
              (Cslib.MachineLearning.trueRisk_mem_Icc ℓ₂ D (hℓ₂01 h)))))
  have hq₁_mem := integral_empiricalRisk_mem_Icc hℓ₁ hℓ₁01 (sampleSecond hjm.le S) Q₁
  have hp₁_mem := stochasticRisk_mem_Icc (D := D) hℓ₁ hℓ₁01 Q₁
  have hq₂_mem := integral_empiricalRisk_mem_Icc hℓ₂ hℓ₂01 (sampleFirst hjm.le S) Q₂
  have hp₂_mem := stochasticRisk_mem_Icc (D := D) hℓ₂ hℓ₂01 Q₂
  have hbd₁ := boundary_integrated_risk hℓ₁ hℓ₁01 (sampleSecond hjm.le S) hQP₁ hS₁
  have hbd₂ := boundary_integrated_risk hℓ₂ hℓ₂01 (sampleFirst hjm.le S) hQP₂ hS₂
  have hconv := binaryKL_convex_comb_le hq₁_mem hp₁_mem hq₂_mem hp₂_mem
    hbd₁.1 hbd₁.2 hbd₂.1 hbd₂.2 hα
  have hone_rpow : ∀ {x : ℝ≥0∞} {r : ℝ}, 1 ≤ x → 0 ≤ r → 1 ≤ x ^ r := fun hx hr =>
    hr.eq_or_lt.elim (fun h => by simp [← h]) (fun h => ENNReal.one_le_rpow hx h)
  have hX₁_ne_of_pos : 0 < c₁ → X₁ (sampleSecond hjm.le S) ≠ ⊤ := fun hc1pos htop => by
    have hr1pos : 0 < r₁ := div_pos hc1pos hM_pos
    have h1le := hone_rpow hX₂_ge1 hr₂.1
    have hp : (X₁ (sampleSecond hjm.le S)) ^ r₁ * (X₂ (sampleFirst hjm.le S)) ^ r₂ = ⊤ := by
      rw [htop, ENNReal.top_rpow_of_pos hr1pos,
        ENNReal.top_mul (ne_of_gt (zero_lt_one.trans_le h1le))]
    rw [hp] at hnot; exact not_lt_of_ge le_top hnot
  have hX₂_ne_of_pos : 0 < c₂ → X₂ (sampleFirst hjm.le S) ≠ ⊤ := fun hc2pos htop => by
    have hr2pos : 0 < r₂ := div_pos hc2pos hM_pos
    have h1le := hone_rpow hX₁_ge1 hr₁.1
    have hp : (X₁ (sampleSecond hjm.le S)) ^ r₁ * (X₂ (sampleFirst hjm.le S)) ^ r₂ = ⊤ := by
      rw [htop, ENNReal.top_rpow_of_pos hr2pos,
        ENNReal.mul_top (ne_of_gt (zero_lt_one.trans_le h1le))]
    rw [hp] at hnot; exact not_lt_of_ge le_top hnot
  have hkl₁_step : α * binaryKL (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁)
        (stochasticRisk ℓ₁ D Q₁) ≤
      c₁ * (klDiv Q₁ P₁).toReal +
        c₁ * Real.log (X₁ (sampleSecond hjm.le S)).toReal := by
    rcases hα.1.eq_or_lt with hα0 | hαpos
    · simp [← hα0, c₁]
    have hle0 := changeOfMeasure_binaryKL_exact hℓ₁ hℓ₁01 hmj (sampleSecond hjm.le S) hQP₁ hS₁
      (hX₁_ne_of_pos (div_pos hαpos hmjR))
    have hmul := mul_le_mul_of_nonneg_left hle0 hc₁_nn
    have hcancel : c₁ * ((m - j : ℕ) : ℝ) = α := div_mul_cancel₀ α hmjR.ne'
    rw [← mul_assoc, hcancel] at hmul
    linarith
  have hkl₂_step : (1 - α) * binaryKL (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂)
        (stochasticRisk ℓ₂ D Q₂) ≤
      c₂ * (klDiv Q₂ P₂).toReal +
        c₂ * Real.log (X₂ (sampleFirst hjm.le S)).toReal := by
    rcases (sub_nonneg.mpr hα.2).eq_or_lt with hα1 | hα1pos
    · simp [← hα1, c₂]
    have hle0 := changeOfMeasure_binaryKL_exact hℓ₂ hℓ₂01 hj0 (sampleFirst hjm.le S) hQP₂ hS₂
      (hX₂_ne_of_pos (div_pos hα1pos hjR))
    have hmul := mul_le_mul_of_nonneg_left hle0 hc₂_nn
    have hcancel : c₂ * (j : ℝ) = 1 - α := div_mul_cancel₀ (1 - α) hjR.ne'
    rw [← mul_assoc, hcancel] at hmul
    linarith
  have hlog_sum : c₁ * Real.log (X₁ (sampleSecond hjm.le S)).toReal +
      c₂ * Real.log (X₂ (sampleFirst hjm.le S)).toReal ≤
      c₁ * Real.log B₁ + c₂ * Real.log B₂ + M * Real.log (1 / δ) := by
    have h1_lt : ((X₁ (sampleSecond hjm.le S)) ^ r₁ *
        (X₂ (sampleFirst hjm.le S)) ^ r₂).toReal < T := by
      have hne_top : (X₁ (sampleSecond hjm.le S)) ^ r₁ *
          (X₂ (sampleFirst hjm.le S)) ^ r₂ ≠ ⊤ := (hnot.trans ENNReal.ofReal_lt_top).ne
      rwa [← ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_lt_ofReal_iff hT_pos] at hnot
    have h1_pos : 0 < ((X₁ (sampleSecond hjm.le S)) ^ r₁ *
        (X₂ (sampleFirst hjm.le S)) ^ r₂).toReal := by
      have hge1 : (1 : ℝ≥0∞) ≤ (X₁ (sampleSecond hjm.le S)) ^ r₁ *
          (X₂ (sampleFirst hjm.le S)) ^ r₂ := by
        simpa using mul_le_mul' (hone_rpow hX₁_ge1 hr₁.1) (hone_rpow hX₂_ge1 hr₂.1)
      exact ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hge1))
        (hnot.trans ENNReal.ofReal_lt_top).ne
    have hlogT : Real.log ((X₁ (sampleSecond hjm.le S)) ^ r₁ *
        (X₂ (sampleFirst hjm.le S)) ^ r₂).toReal ≤ Real.log T :=
      (Real.log_lt_log h1_pos h1_lt).le
    have hlogT_eq : Real.log T = r₁ * Real.log B₁ + r₂ * Real.log B₂ + Real.log (1 / δ) := by
      rw [show T = (B₁ ^ r₁ * B₂ ^ r₂) * (1 / δ) by simp [T, div_eq_mul_inv],
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hB₁_pos, Real.log_rpow hB₂_pos]
    have hprod_toReal : ((X₁ (sampleSecond hjm.le S)) ^ r₁ *
        (X₂ (sampleFirst hjm.le S)) ^ r₂).toReal =
        (X₁ (sampleSecond hjm.le S)).toReal ^ r₁ *
          (X₂ (sampleFirst hjm.le S)).toReal ^ r₂ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_rpow]
    have hterm1 : c₁ * Real.log (X₁ (sampleSecond hjm.le S)).toReal =
        M * Real.log ((X₁ (sampleSecond hjm.le S)).toReal ^ r₁) := by
      rcases hc₁_nn.eq_or_lt with h0 | hc1pos
      · simp [← h0, r₁]
      have hpos1 : 0 < (X₁ (sampleSecond hjm.le S)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hX₁_ge1)) (hX₁_ne_of_pos hc1pos)
      rw [Real.log_rpow hpos1, ← mul_assoc, mul_div_cancel₀ _ hM_pos.ne']
    have hterm2 : c₂ * Real.log (X₂ (sampleFirst hjm.le S)).toReal =
        M * Real.log ((X₂ (sampleFirst hjm.le S)).toReal ^ r₂) := by
      rcases hc₂_nn.eq_or_lt with h0 | hc2pos
      · simp [← h0, r₂]
      have hpos2 : 0 < (X₂ (sampleFirst hjm.le S)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hX₂_ge1)) (hX₂_ne_of_pos hc2pos)
      rw [Real.log_rpow hpos2, ← mul_assoc, mul_div_cancel₀ _ hM_pos.ne']
    rw [hprod_toReal] at h1_pos hlogT
    have hpos_a : (X₁ (sampleSecond hjm.le S)).toReal ^ r₁ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1_pos; exact lt_irrefl 0 h1_pos
    have hpos_b : (X₂ (sampleFirst hjm.le S)).toReal ^ r₂ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1_pos; exact lt_irrefl 0 h1_pos
    rw [Real.log_mul hpos_a hpos_b, hlogT_eq] at hlogT
    have hmul := mul_le_mul_of_nonneg_left hlogT hM_pos.le
    rw [hterm1, hterm2]
    have hMr1 : M * r₁ = c₁ := mul_div_cancel₀ _ hM_pos.ne'
    have hMr2 : M * r₂ = c₂ := mul_div_cancel₀ _ hM_pos.ne'
    rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, hMr1, hMr2] at hmul
    linarith
  linarith

/-- **Theorem 3 (repaired general `α ∈ [0, 1]`, fixed priors, `1 - δ` probability form,
`theo:data-dependent_kl`, `main.tex:817-823`)**: with probability at least `1 - δ` over
`S ∼ D^m`, every pair `(Q₁, Q₂)` with finite KL divergences satisfies the repaired bound. -/
theorem dataDependent_pacBayes_kl_general_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ₁ : H₁ → Z → ℝ} {ℓ₂ : H₂ → Z → ℝ}
    (hℓ₁ : Measurable (Function.uncurry ℓ₁)) (hℓ₂ : Measurable (Function.uncurry ℓ₂))
    (hℓ₁01 : ∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) (hℓ₂01 : ∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    (P₁ : Measure H₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure H₂) [IsProbabilityMeasure P₂]
    {δ α : ℝ} (hδ : 0 < δ) (hα : α ∈ Icc (0 : ℝ) 1) :
    let c₁ : ℝ := α / (m - j : ℕ)
    let c₂ : ℝ := (1 - α) / j
    let M : ℝ := max c₁ c₂
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ (Q₁ : Measure H₁) (Q₂ : Measure H₂),
        IsProbabilityMeasure Q₁ → IsProbabilityMeasure Q₂ →
        klDiv Q₁ P₁ ≠ ⊤ → klDiv Q₂ P₂ ≠ ⊤ →
        binaryKL
          (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁) +
            (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂))
          (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂) ≤
          c₁ * (klDiv Q₁ P₁).toReal + c₂ * (klDiv Q₂ P₂).toReal +
            c₁ * Real.log (2 * √((m - j : ℕ) : ℝ)) + c₂ * Real.log (2 * √(j : ℝ)) +
            M * Real.log (1 / δ)} := by
  intro c₁ c₂ M
  have hge := prob_compl_ge_one_sub_of_le (μ := Measure.pi (fun _ : Fin m => D)) hδ.le
    (dataDependent_pacBayes_kl_general (D := D) hℓ₁ hℓ₂ hℓ₁01 hℓ₂01 hj0 hjm P₁ P₂ hδ hα)
  refine hge.trans (measure_mono fun S hS Q₁ Q₂ hQ₁ hQ₂ hQP₁ hQP₂ => ?_)
  by_contra hnot
  exact hS ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, lt_of_not_ge hnot⟩

/-- **Theorem 3 (proportional split weight `α = (m - j) / m`, fixed priors,
`theo:data-dependent_kl`, `main.tex:817-823`)**: specialization of
`dataDependent_pacBayes_kl_general` recovering the exact `4√(j(m - j)) / δ` constant and
`1 / m` normalization. -/
theorem dataDependent_pacBayes_kl_proportional {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ₁ : H₁ → Z → ℝ} {ℓ₂ : H₂ → Z → ℝ}
    (hℓ₁ : Measurable (Function.uncurry ℓ₁)) (hℓ₂ : Measurable (Function.uncurry ℓ₂))
    (hℓ₁01 : ∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) (hℓ₂01 : ∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    (P₁ : Measure H₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure H₂) [IsProbabilityMeasure P₂] {δ : ℝ} (hδ : 0 < δ) :
    let α : ℝ := ((m - j : ℕ) : ℝ) / m
    Measure.pi (fun _ : Fin m => D) {S | ∃ (Q₁ : Measure H₁) (Q₂ : Measure H₂),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      klDiv Q₁ P₁ ≠ ⊤ ∧ klDiv Q₂ P₂ ≠ ⊤ ∧
      ((klDiv Q₁ P₁).toReal + (klDiv Q₂ P₂).toReal +
        Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ)) / m <
        binaryKL
          (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁) +
            (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂))
          (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂)} ≤
      ENNReal.ofReal δ := by
  intro α
  have hm0 : 0 < m := hj0.trans hjm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hjR : (0 : ℝ) < j := Nat.cast_pos.2 hj0
  have hmjR : (0 : ℝ) < (m - j : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hjm)
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
    (div_le_one hmR).mpr (by exact_mod_cast Nat.sub_le m j)⟩
  have h1sub : 1 - α = (j : ℝ) / m := by
    simp only [α]
    rw [Nat.cast_sub hjm.le]
    field_simp [hmR.ne']
    ring
  have hc1 : α / ((m - j : ℕ) : ℝ) = 1 / (m : ℝ) := by
    simp only [α]; field_simp [hmR.ne', hmjR.ne']
  have hc2 : (1 - α) / (j : ℝ) = 1 / (m : ℝ) := by
    rw [h1sub]; field_simp [hmR.ne', hjR.ne']
  have hlog_eq : (1 / (m : ℝ)) * Real.log (2 * √((m - j : ℕ) : ℝ)) +
      (1 / (m : ℝ)) * Real.log (2 * √(j : ℝ)) + (1 / (m : ℝ)) * Real.log (1 / δ) =
      Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ) / m := by
    have hprod : (2 * √((m - j : ℕ) : ℝ)) * (2 * √(j : ℝ)) * (1 / δ) =
        4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ := by
      rw [Real.sqrt_mul hjR.le]; ring
    have hlog_prod : Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ) =
        Real.log (2 * √((m - j : ℕ) : ℝ)) + Real.log (2 * √(j : ℝ)) + Real.log (1 / δ) := by
      rw [← hprod, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    rw [hlog_prod]
    ring
  have hgen := dataDependent_pacBayes_kl_general (D := D) hℓ₁ hℓ₂ hℓ₁01 hℓ₂01 hj0 hjm P₁ P₂ hδ hα
  refine (measure_mono fun S hS => ?_).trans hgen
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, hlt⟩ := hS
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, ?_⟩
  simp only [hc1, hc2, max_self]
  have hrhs : ((klDiv Q₁ P₁).toReal + (klDiv Q₂ P₂).toReal +
        Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ)) / m =
      (1 / (m : ℝ)) * (klDiv Q₁ P₁).toReal + (1 / (m : ℝ)) * (klDiv Q₂ P₂).toReal +
        ((1 / (m : ℝ)) * Real.log (2 * √((m - j : ℕ) : ℝ)) +
        (1 / (m : ℝ)) * Real.log (2 * √(j : ℝ)) + (1 / (m : ℝ)) * Real.log (1 / δ)) := by
    rw [hlog_eq]; ring
  linarith

/-- **Theorem 3 (proportional split weight `α = (m - j) / m`, fixed priors, `1 - δ` form,
`theo:data-dependent_kl`, `main.tex:817-823`)**: with probability at least `1 - δ`. -/
theorem dataDependent_pacBayes_kl_proportional_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ₁ : H₁ → Z → ℝ} {ℓ₂ : H₂ → Z → ℝ}
    (hℓ₁ : Measurable (Function.uncurry ℓ₁)) (hℓ₂ : Measurable (Function.uncurry ℓ₂))
    (hℓ₁01 : ∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) (hℓ₂01 : ∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    (P₁ : Measure H₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure H₂) [IsProbabilityMeasure P₂] {δ : ℝ} (hδ : 0 < δ) :
    let α : ℝ := ((m - j : ℕ) : ℝ) / m
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ (Q₁ : Measure H₁) (Q₂ : Measure H₂),
        IsProbabilityMeasure Q₁ → IsProbabilityMeasure Q₂ →
        klDiv Q₁ P₁ ≠ ⊤ → klDiv Q₂ P₂ ≠ ⊤ →
        binaryKL
          (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁) +
            (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂))
          (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂) ≤
          ((klDiv Q₁ P₁).toReal + (klDiv Q₂ P₂).toReal +
            Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ)) / m} := by
  intro α
  have hge := prob_compl_ge_one_sub_of_le (μ := Measure.pi (fun _ : Fin m => D)) hδ.le
    (dataDependent_pacBayes_kl_proportional (D := D) hℓ₁ hℓ₂ hℓ₁01 hℓ₂01 hj0 hjm P₁ P₂ hδ)
  refine hge.trans (measure_mono fun S hS Q₁ Q₂ hQ₁ hQ₂ hQP₁ hQP₂ => ?_)
  by_contra hnot
  exact hS ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, lt_of_not_ge hnot⟩

/-- **Theorem 3 (repaired data-dependent split priors via Markov kernels and weighted AM–GM,
`theo:data-dependent_kl`, `main.tex:815-823`)**: when `P₁ : Kernel (Fin j → Z) H₁` depends
measurably on `S_{≤ j}` and `P₂ : Kernel (Fin (m - j) → Z) H₂` depends measurably on `S_{> j}`,
the cross-bounding exponential moments are generally dependent. Applying Young's inequality
(`ENNReal.young_inequality`) yields the sharp bound with `(c₁ + c₂) log(1 / δ)` (improving by a
factor of `4` inside the logarithm over a naive `δ / 2` union bound, with zero extra measurability
hypotheses). -/
theorem dataDependent_pacBayes_kl_cross {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ₁ : H₁ → Z → ℝ} {ℓ₂ : H₂ → Z → ℝ}
    (hℓ₁ : Measurable (Function.uncurry ℓ₁)) (hℓ₂ : Measurable (Function.uncurry ℓ₂))
    (hℓ₁01 : ∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) (hℓ₂01 : ∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    (P₁ : Kernel (Fin j → Z) H₁) [IsMarkovKernel P₁]
    (P₂ : Kernel (Fin (m - j) → Z) H₂) [IsMarkovKernel P₂]
    {δ α : ℝ} (hδ : 0 < δ) (hα : α ∈ Icc (0 : ℝ) 1) :
    let c₁ : ℝ := α / (m - j : ℕ)
    let c₂ : ℝ := (1 - α) / j
    Measure.pi (fun _ : Fin m => D) {S | ∃ (Q₁ : Measure H₁) (Q₂ : Measure H₂),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      klDiv Q₁ (P₁ (sampleFirst hjm.le S)) ≠ ⊤ ∧ klDiv Q₂ (P₂ (sampleSecond hjm.le S)) ≠ ⊤ ∧
      c₁ * (klDiv Q₁ (P₁ (sampleFirst hjm.le S))).toReal +
        c₂ * (klDiv Q₂ (P₂ (sampleSecond hjm.le S))).toReal +
        c₁ * Real.log (2 * √((m - j : ℕ) : ℝ)) + c₂ * Real.log (2 * √(j : ℝ)) +
        (c₁ + c₂) * Real.log (1 / δ) <
        binaryKL
          (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁) +
            (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂))
          (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂)} ≤
      ENNReal.ofReal δ := by
  intro c₁ c₂
  have hmj : 0 < m - j := Nat.sub_pos_of_lt hjm
  have hjR : (0 : ℝ) < j := Nat.cast_pos.2 hj0
  have hmjR : (0 : ℝ) < (m - j : ℕ) := Nat.cast_pos.2 hmj
  have hc₁_nn : 0 ≤ c₁ := div_nonneg hα.1 hmjR.le
  have hc₂_nn : 0 ≤ c₂ := div_nonneg (sub_nonneg.mpr hα.2) hjR.le
  set Sc : ℝ := c₁ + c₂
  have hSc_pos : 0 < Sc := by
    rcases le_or_gt α (1 / 2) with h | h
    · exact add_pos_of_nonneg_of_pos hc₁_nn (div_pos (by linarith) hjR)
    · exact add_pos_of_pos_of_nonneg (div_pos (by linarith) hmjR) hc₂_nn
  set lam₁ : ℝ := c₁ / Sc
  set lam₂ : ℝ := c₂ / Sc
  have hlam₁_nn : 0 ≤ lam₁ := div_nonneg hc₁_nn hSc_pos.le
  have hlam₂_nn : 0 ≤ lam₂ := div_nonneg hc₂_nn hSc_pos.le
  have hlam_sum : lam₁ + lam₂ = 1 := by
    simp only [lam₁, lam₂, Sc]
    field_simp [hSc_pos.ne']
    exact div_self hSc_pos.ne'
  set B₁ : ℝ := 2 * √((m - j : ℕ) : ℝ)
  set B₂ : ℝ := 2 * √(j : ℝ)
  have hB₁_pos : 0 < B₁ := by positivity
  have hB₂_pos : 0 < B₂ := by positivity
  set μ₁ := Measure.pi (fun _ : Fin j => D)
  set μ₂ := Measure.pi (fun _ : Fin (m - j) => D)
  have htr₁_m : Measurable (deterministicRisk ℓ₁ D) := measurable_trueRisk_of_measurable hℓ₁ hℓ₁01
  have htr₂_m : Measurable (deterministicRisk ℓ₂ D) := measurable_trueRisk_of_measurable hℓ₂ hℓ₂01
  set κ₁ : Kernel ((Fin j → Z) × (Fin (m - j) → Z)) H₁ := P₁.comap Prod.fst measurable_fst
  set κ₂ : Kernel ((Fin j → Z) × (Fin (m - j) → Z)) H₂ := P₂.comap Prod.snd measurable_snd
  set f₁ : ((Fin j → Z) × (Fin (m - j) → Z)) × H₁ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (((m - j : ℕ) : ℝ) *
      binaryKL (empiricalRisk ℓ₁ q.1.2 q.2) (deterministicRisk ℓ₁ D q.2)))
  set f₂ : ((Fin j → Z) × (Fin (m - j) → Z)) × H₂ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp ((j : ℝ) *
      binaryKL (empiricalRisk ℓ₂ q.1.1 q.2) (deterministicRisk ℓ₂ D q.2)))
  have hf₁_m : Measurable f₁ := by
    have hcomp : Measurable fun q : ((Fin j → Z) × (Fin (m - j) → Z)) × H₁ =>
        empiricalRisk ℓ₁ q.1.2 q.2 :=
      (measurable_empiricalRisk_prod hℓ₁ (m - j)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (measurable_const.mul
      (measurable_binaryKL_comp hcomp (htr₁_m.comp measurable_snd))).exp.ennreal_ofReal
  have hf₂_m : Measurable f₂ := by
    have hcomp : Measurable fun q : ((Fin j → Z) × (Fin (m - j) → Z)) × H₂ =>
        empiricalRisk ℓ₂ q.1.1 q.2 :=
      (measurable_empiricalRisk_prod hℓ₂ j).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (measurable_const.mul
      (measurable_binaryKL_comp hcomp (htr₂_m.comp measurable_snd))).exp.ennreal_ofReal
  set X₁ : (Fin j → Z) × (Fin (m - j) → Z) → ℝ≥0∞ := fun p => ∫⁻ h, f₁ (p, h) ∂(P₁ p.1)
  set X₂ : (Fin j → Z) × (Fin (m - j) → Z) → ℝ≥0∞ := fun p => ∫⁻ h, f₂ (p, h) ∂(P₂ p.2)
  have hX₁_m : Measurable X₁ := by
    have h := hf₁_m.lintegral_kernel_prod_right' (κ := κ₁)
    simpa only [κ₁, Kernel.comap_apply] using h
  have hX₂_m : Measurable X₂ := by
    have h := hf₂_m.lintegral_kernel_prod_right' (κ := κ₂)
    simpa only [κ₂, Kernel.comap_apply] using h
  have hEX₁ : ∫⁻ p, X₁ p ∂(μ₁.prod μ₂) ≤ ENNReal.ofReal B₁ := by
    rw [lintegral_prod _ hX₁_m.aemeasurable]
    calc ∫⁻ S₁, ∫⁻ S₂, X₁ (S₁, S₂) ∂μ₂ ∂μ₁
        ≤ ∫⁻ _S₁, ENNReal.ofReal B₁ ∂μ₁ := lintegral_mono fun S₁ => by
            have hFm : Measurable (Function.uncurry fun (S₂ : Fin (m - j) → Z) (h : H₁) =>
                f₁ ((S₁, S₂), h)) :=
              hf₁_m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
            rw [show (fun S₂ => X₁ (S₁, S₂)) = fun S₂ => ∫⁻ h, f₁ ((S₁, S₂), h) ∂(P₁ S₁) from rfl,
              lintegral_lintegral_swap hFm.aemeasurable]
            calc ∫⁻ h, ∫⁻ S₂, f₁ ((S₁, S₂), h) ∂μ₂ ∂(P₁ S₁)
                ≤ ∫⁻ _h, ENNReal.ofReal B₁ ∂(P₁ S₁) := lintegral_mono fun h => by
                    have hℓi : Measurable (ℓ₁ h) :=
                      hℓ₁.comp (measurable_const.prodMk measurable_id)
                    have hh := lintegral_exp_mul_binaryKL_sum_div_le_two_sqrt
                      (ι := Fin (m - j)) (μ := D) (by simpa using hmj) hℓi (hℓ₁01 h)
                    simp only [Fintype.card_fin] at hh
                    simpa only [f₁, B₁, empiricalRisk_eq_sum_div,
                      deterministicRisk_eq_integral] using hh
              _ = ENNReal.ofReal B₁ := by simp
      _ = ENNReal.ofReal B₁ := by simp
  have hEX₂ : ∫⁻ p, X₂ p ∂(μ₁.prod μ₂) ≤ ENNReal.ofReal B₂ := by
    rw [lintegral_prod_symm _ hX₂_m.aemeasurable]
    calc ∫⁻ S₂, ∫⁻ S₁, X₂ (S₁, S₂) ∂μ₁ ∂μ₂
        ≤ ∫⁻ _S₂, ENNReal.ofReal B₂ ∂μ₂ := lintegral_mono fun S₂ => by
            have hFm : Measurable (Function.uncurry fun (S₁ : Fin j → Z) (h : H₂) =>
                f₂ ((S₁, S₂), h)) :=
              hf₂_m.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
            rw [show (fun S₁ => X₂ (S₁, S₂)) = fun S₁ => ∫⁻ h, f₂ ((S₁, S₂), h) ∂(P₂ S₂) from rfl,
              lintegral_lintegral_swap hFm.aemeasurable]
            calc ∫⁻ h, ∫⁻ S₁, f₂ ((S₁, S₂), h) ∂μ₁ ∂(P₂ S₂)
                ≤ ∫⁻ _h, ENNReal.ofReal B₂ ∂(P₂ S₂) := lintegral_mono fun h => by
                    have hℓi : Measurable (ℓ₂ h) :=
                      hℓ₂.comp (measurable_const.prodMk measurable_id)
                    have hh := lintegral_exp_mul_binaryKL_sum_div_le_two_sqrt
                      (ι := Fin j) (μ := D) (by simpa using hj0) hℓi (hℓ₂01 h)
                    simp only [Fintype.card_fin] at hh
                    simpa only [f₂, B₂, empiricalRisk_eq_sum_div,
                      deterministicRisk_eq_integral] using hh
              _ = ENNReal.ofReal B₂ := by simp
      _ = ENNReal.ofReal B₂ := by simp
  -- Weighted geometric mean `Y p = (X₁ p / B₁)^lam₁ * (X₂ p / B₂)^lam₂` has expectation `≤ 1`.
  set Y : (Fin j → Z) × (Fin (m - j) → Z) → ℝ≥0∞ := fun p =>
    (X₁ p / ENNReal.ofReal B₁) ^ lam₁ * (X₂ p / ENNReal.ofReal B₂) ^ lam₂
  have hY_m : Measurable Y :=
    ((hX₁_m.div_const _).pow_const lam₁).mul ((hX₂_m.div_const _).pow_const lam₂)
  have hEX₁_div : ∫⁻ p, X₁ p / ENNReal.ofReal B₁ ∂(μ₁.prod μ₂) ≤ 1 := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hX₁_m, ← div_eq_mul_inv]
    exact (ENNReal.div_le_div_right hEX₁ _).trans_eq
      (ENNReal.div_self (ENNReal.ofReal_pos.2 hB₁_pos).ne' ENNReal.ofReal_ne_top)
  have hEX₂_div : ∫⁻ p, X₂ p / ENNReal.ofReal B₂ ∂(μ₁.prod μ₂) ≤ 1 := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hX₂_m, ← div_eq_mul_inv]
    exact (ENNReal.div_le_div_right hEX₂ _).trans_eq
      (ENNReal.div_self (ENNReal.ofReal_pos.2 hB₂_pos).ne' ENNReal.ofReal_ne_top)
  have hEY : ∫⁻ p, Y p ∂(μ₁.prod μ₂) ≤ 1 := by
    rcases hlam₁_nn.eq_or_lt with h10 | h1pos
    · have h21 : lam₂ = 1 := by linarith
      have hYeq : Y = fun p => X₂ p / ENNReal.ofReal B₂ := by
        ext p; simp [Y, ← h10, h21]
      rw [hYeq]; exact hEX₂_div
    rcases hlam₂_nn.eq_or_lt with h20 | h2pos
    · have h11 : lam₁ = 1 := by linarith
      have hYeq : Y = fun p => X₁ p / ENNReal.ofReal B₁ := by
        ext p; simp [Y, ← h20, h11]
      rw [hYeq]; exact hEX₁_div
    have hlam₁_lt : lam₁ < 1 := by linarith
    have hconj : Real.HolderConjugate lam₁⁻¹ lam₂⁻¹ :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ h1pos).2 hlam₁_lt, by
        simp only [inv_inv, hlam_sum]⟩
    have hpt : ∀ p, Y p ≤
        (X₁ p / ENNReal.ofReal B₁) * ENNReal.ofReal lam₁ +
          (X₂ p / ENNReal.ofReal B₂) * ENNReal.ofReal lam₂ := by
      intro p
      have hy := ENNReal.young_inequality ((X₁ p / ENNReal.ofReal B₁) ^ lam₁)
        ((X₂ p / ENNReal.ofReal B₂) ^ lam₂) hconj
      have hr1 : ((X₁ p / ENNReal.ofReal B₁) ^ lam₁) ^ lam₁⁻¹ = X₁ p / ENNReal.ofReal B₁ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h1pos.ne', ENNReal.rpow_one]
      have hr2 : ((X₂ p / ENNReal.ofReal B₂) ^ lam₂) ^ lam₂⁻¹ = X₂ p / ENNReal.ofReal B₂ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h2pos.ne', ENNReal.rpow_one]
      have hd1 : ∀ a : ℝ≥0∞, a / ENNReal.ofReal lam₁⁻¹ = a * ENNReal.ofReal lam₁ := fun a => by
        rw [ENNReal.ofReal_inv_of_pos h1pos, div_eq_mul_inv, inv_inv]
      have hd2 : ∀ a : ℝ≥0∞, a / ENNReal.ofReal lam₂⁻¹ = a * ENNReal.ofReal lam₂ := fun a => by
        rw [ENNReal.ofReal_inv_of_pos h2pos, div_eq_mul_inv, inv_inv]
      simpa only [Y, hr1, hr2, hd1, hd2] using hy
    calc ∫⁻ p, Y p ∂(μ₁.prod μ₂)
        ≤ ∫⁻ p, ((X₁ p / ENNReal.ofReal B₁) * ENNReal.ofReal lam₁ +
            (X₂ p / ENNReal.ofReal B₂) * ENNReal.ofReal lam₂) ∂(μ₁.prod μ₂) :=
          lintegral_mono hpt
      _ = (∫⁻ p, X₁ p / ENNReal.ofReal B₁ ∂(μ₁.prod μ₂)) * ENNReal.ofReal lam₁ +
            (∫⁻ p, X₂ p / ENNReal.ofReal B₂ ∂(μ₁.prod μ₂)) * ENNReal.ofReal lam₂ := by
          rw [lintegral_add_left ((hX₁_m.div_const _).mul_const _),
            lintegral_mul_const _ (hX₁_m.div_const _),
            lintegral_mul_const _ (hX₂_m.div_const _)]
      _ ≤ 1 * ENNReal.ofReal lam₁ + 1 * ENNReal.ofReal lam₂ :=
          add_le_add (mul_le_mul_of_nonneg_right hEX₁_div zero_le)
            (mul_le_mul_of_nonneg_right hEX₂_div zero_le)
      _ = 1 := by
          rw [one_mul, one_mul, ← ENNReal.ofReal_add hlam₁_nn hlam₂_nn, hlam_sum,
            ENNReal.ofReal_one]
  set split : (Fin m → Z) → (Fin j → Z) × (Fin (m - j) → Z) :=
    fun S => (sampleFirst hjm.le S, sampleSecond hjm.le S)
  have hmp := measurePreserving_sampleSplit (D := D) hjm.le
  have hYsplit_m : Measurable (Y ∘ split) := hY_m.comp hmp.measurable
  have hmarkov : Measure.pi (fun _ : Fin m => D)
      {S | ENNReal.ofReal (1 / δ) ≤ Y (split S)} ≤ ENNReal.ofReal δ := by
    have h1δ : 0 < 1 / δ := one_div_pos.2 hδ
    refine (meas_ge_le_lintegral_div hYsplit_m.aemeasurable
      (ENNReal.ofReal_pos.2 h1δ).ne' ENNReal.ofReal_ne_top).trans ?_
    change (∫⁻ a, Y (sampleFirst hjm.le a, sampleSecond hjm.le a)
      ∂Measure.pi fun _ : Fin m => D) / ENNReal.ofReal (1 / δ) ≤ ENNReal.ofReal δ
    rw [hmp.lintegral_comp hY_m]
    refine (ENNReal.div_le_div_right hEY _).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos h1δ, one_div_one_div]
  -- Kernel-Tonelli a.e. boundary preservation for `P₁ S₁` on `S₂` and `P₂ S₂` on `S₁`.
  have hae₁ := hmp.quasiMeasurePreserving.ae (ae_kernel_boundary hℓ₁ hℓ₁01 hmj μ₁ P₁)
  have hswap : MeasurePreserving (Prod.swap : (Fin j → Z) × (Fin (m - j) → Z) → _)
      (μ₁.prod μ₂) (μ₂.prod μ₁) := ⟨measurable_swap, Measure.prod_swap⟩
  have hae₂_prod : ∀ᵐ p ∂(μ₁.prod μ₂), ∀ᵐ h ∂(P₂ p.2),
      (deterministicRisk ℓ₂ D h = 0 → empiricalRisk ℓ₂ p.1 h = 0) ∧
        (deterministicRisk ℓ₂ D h = 1 → empiricalRisk ℓ₂ p.1 h = 1) :=
    hswap.quasiMeasurePreserving.ae (ae_kernel_boundary hℓ₂ hℓ₂01 hj0 μ₂ P₂)
  have hae₂ := hmp.quasiMeasurePreserving.ae hae₂_prod
  refine le_trans (measure_mono_ae ?_) hmarkov
  filter_upwards [hae₁, hae₂] with S hS₁ hS₂ hbad
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, hlt⟩ := hbad
  by_contra hnot
  rw [not_le] at hnot
  have hX₁_ge1 : (1 : ℝ≥0∞) ≤ X₁ (split S) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _h, (1 : ℝ≥0∞) ∂(P₁ (sampleFirst hjm.le S)) := by simp
      _ ≤ X₁ (split S) := lintegral_mono fun h => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hmjR.le
            (binaryKL_nonneg (Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ₁ _ (hℓ₁01 h))
              (Cslib.MachineLearning.trueRisk_mem_Icc ℓ₁ D (hℓ₁01 h)))))
  have hX₂_ge1 : (1 : ℝ≥0∞) ≤ X₂ (split S) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _h, (1 : ℝ≥0∞) ∂(P₂ (sampleSecond hjm.le S)) := by simp
      _ ≤ X₂ (split S) := lintegral_mono fun h => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hjR.le
            (binaryKL_nonneg (Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ₂ _ (hℓ₂01 h))
              (Cslib.MachineLearning.trueRisk_mem_Icc ℓ₂ D (hℓ₂01 h)))))
  have hX₁_div_pos : (0 : ℝ≥0∞) < X₁ (split S) / ENNReal.ofReal B₁ := by
    exact lt_of_lt_of_le (ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top)
      (ENNReal.div_le_div_right hX₁_ge1 _)
  have hX₂_div_pos : (0 : ℝ≥0∞) < X₂ (split S) / ENNReal.ofReal B₂ := by
    exact lt_of_lt_of_le (ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top)
      (ENNReal.div_le_div_right hX₂_ge1 _)
  have hX₁_ne_of_pos : 0 < c₁ → X₁ (split S) ≠ ⊤ := fun hc1pos htop => by
    have hlam1_pos : 0 < lam₁ := div_pos hc1pos hSc_pos
    have hpos2 : (X₂ (split S) / ENNReal.ofReal B₂) ^ lam₂ ≠ 0 := by
      rcases hlam₂_nn.eq_or_lt with h0 | h2pos
      · simp [← h0]
      · exact ne_of_gt (ENNReal.rpow_pos_of_nonneg hX₂_div_pos hlam₂_nn)
    have hp : Y (split S) = ⊤ := by
      simp only [Y, htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
        ENNReal.top_rpow_of_pos hlam1_pos, ENNReal.top_mul hpos2]
    rw [hp] at hnot; exact not_lt_of_ge le_top hnot
  have hX₂_ne_of_pos : 0 < c₂ → X₂ (split S) ≠ ⊤ := fun hc2pos htop => by
    have hlam2_pos : 0 < lam₂ := div_pos hc2pos hSc_pos
    have hpos1 : (X₁ (split S) / ENNReal.ofReal B₁) ^ lam₁ ≠ 0 := by
      rcases hlam₁_nn.eq_or_lt with h0 | h1pos
      · simp [← h0]
      · exact ne_of_gt (ENNReal.rpow_pos_of_nonneg hX₁_div_pos hlam₁_nn)
    have hp : Y (split S) = ⊤ := by
      simp only [Y, htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
        ENNReal.top_rpow_of_pos hlam2_pos, ENNReal.mul_top hpos1]
    rw [hp] at hnot; exact not_lt_of_ge le_top hnot
  have hq₁_mem := integral_empiricalRisk_mem_Icc hℓ₁ hℓ₁01 (sampleSecond hjm.le S) Q₁
  have hp₁_mem := stochasticRisk_mem_Icc (D := D) hℓ₁ hℓ₁01 Q₁
  have hq₂_mem := integral_empiricalRisk_mem_Icc hℓ₂ hℓ₂01 (sampleFirst hjm.le S) Q₂
  have hp₂_mem := stochasticRisk_mem_Icc (D := D) hℓ₂ hℓ₂01 Q₂
  have hbd₁ := boundary_integrated_risk hℓ₁ hℓ₁01 (sampleSecond hjm.le S) hQP₁ hS₁
  have hbd₂ := boundary_integrated_risk hℓ₂ hℓ₂01 (sampleFirst hjm.le S) hQP₂ hS₂
  have hconv := binaryKL_convex_comb_le hq₁_mem hp₁_mem hq₂_mem hp₂_mem
    hbd₁.1 hbd₁.2 hbd₂.1 hbd₂.2 hα
  have hkl₁_step : α * binaryKL (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁)
        (stochasticRisk ℓ₁ D Q₁) ≤
      c₁ * (klDiv Q₁ (P₁ (sampleFirst hjm.le S))).toReal +
        c₁ * Real.log (X₁ (split S)).toReal := by
    rcases hα.1.eq_or_lt with hα0 | hαpos
    · simp [← hα0, c₁]
    have hle0 := changeOfMeasure_binaryKL_exact hℓ₁ hℓ₁01 hmj (sampleSecond hjm.le S) hQP₁ hS₁
      (hX₁_ne_of_pos (div_pos hαpos hmjR))
    have hmul := mul_le_mul_of_nonneg_left hle0 hc₁_nn
    have hcancel : c₁ * ((m - j : ℕ) : ℝ) = α := div_mul_cancel₀ α hmjR.ne'
    rw [← mul_assoc, hcancel] at hmul
    linarith
  have hkl₂_step : (1 - α) * binaryKL (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂)
        (stochasticRisk ℓ₂ D Q₂) ≤
      c₂ * (klDiv Q₂ (P₂ (sampleSecond hjm.le S))).toReal +
        c₂ * Real.log (X₂ (split S)).toReal := by
    rcases (sub_nonneg.mpr hα.2).eq_or_lt with hα1 | hα1pos
    · simp [← hα1, c₂]
    have hle0 := changeOfMeasure_binaryKL_exact hℓ₂ hℓ₂01 hj0 (sampleFirst hjm.le S) hQP₂ hS₂
      (hX₂_ne_of_pos (div_pos hα1pos hjR))
    have hmul := mul_le_mul_of_nonneg_left hle0 hc₂_nn
    have hcancel : c₂ * (j : ℝ) = 1 - α := div_mul_cancel₀ (1 - α) hjR.ne'
    rw [← mul_assoc, hcancel] at hmul
    linarith
  have hlog_sum : c₁ * Real.log (X₁ (split S)).toReal + c₂ * Real.log (X₂ (split S)).toReal ≤
      c₁ * Real.log B₁ + c₂ * Real.log B₂ + (c₁ + c₂) * Real.log (1 / δ) := by
    have hY_ne_top : Y (split S) ≠ ⊤ := (hnot.trans ENNReal.ofReal_lt_top).ne
    have hY_pos_enn : (0 : ℝ≥0∞) < Y (split S) := by
      have hp1 : (0 : ℝ≥0∞) < (X₁ (split S) / ENNReal.ofReal B₁) ^ lam₁ := by
        rcases hlam₁_nn.eq_or_lt with h0 | _
        · simp [← h0]
        · exact ENNReal.rpow_pos_of_nonneg hX₁_div_pos hlam₁_nn
      have hp2 : (0 : ℝ≥0∞) < (X₂ (split S) / ENNReal.ofReal B₂) ^ lam₂ := by
        rcases hlam₂_nn.eq_or_lt with h0 | _
        · simp [← h0]
        · exact ENNReal.rpow_pos_of_nonneg hX₂_div_pos hlam₂_nn
      exact ENNReal.mul_pos hp1.ne' hp2.ne'
    have hY_pos : 0 < (Y (split S)).toReal := ENNReal.toReal_pos hY_pos_enn.ne' hY_ne_top
    have hY_lt : (Y (split S)).toReal < 1 / δ := by
      rwa [← ENNReal.ofReal_toReal hY_ne_top, ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hδ)]
        at hnot
    have hlogY : Real.log (Y (split S)).toReal ≤ Real.log (1 / δ) :=
      (Real.log_lt_log hY_pos hY_lt).le
    have hY_toReal : (Y (split S)).toReal =
        ((X₁ (split S)).toReal / B₁) ^ lam₁ * ((X₂ (split S)).toReal / B₂) ^ lam₂ := by
      simp only [Y]
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_div, ENNReal.toReal_div,
        ENNReal.toReal_ofReal hB₁_pos.le, ENNReal.toReal_ofReal hB₂_pos.le]
    have hterm1 : c₁ * (Real.log (X₁ (split S)).toReal - Real.log B₁) =
        Sc * Real.log (((X₁ (split S)).toReal / B₁) ^ lam₁) := by
      rcases hc₁_nn.eq_or_lt with h0 | hc1pos
      · simp [← h0, lam₁]
      have hpos1 : 0 < (X₁ (split S)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hX₁_ge1)) (hX₁_ne_of_pos hc1pos)
      rw [Real.log_rpow (div_pos hpos1 hB₁_pos), Real.log_div hpos1.ne' hB₁_pos.ne',
        ← mul_assoc, mul_div_cancel₀ _ hSc_pos.ne']
    have hterm2 : c₂ * (Real.log (X₂ (split S)).toReal - Real.log B₂) =
        Sc * Real.log (((X₂ (split S)).toReal / B₂) ^ lam₂) := by
      rcases hc₂_nn.eq_or_lt with h0 | hc2pos
      · simp [← h0, lam₂]
      have hpos2 : 0 < (X₂ (split S)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hX₂_ge1)) (hX₂_ne_of_pos hc2pos)
      rw [Real.log_rpow (div_pos hpos2 hB₂_pos), Real.log_div hpos2.ne' hB₂_pos.ne',
        ← mul_assoc, mul_div_cancel₀ _ hSc_pos.ne']
    rw [hY_toReal] at hY_pos hlogY
    have ha_ne : ((X₁ (split S)).toReal / B₁) ^ lam₁ ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hY_pos; exact lt_irrefl 0 hY_pos
    have hb_ne : ((X₂ (split S)).toReal / B₂) ^ lam₂ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hY_pos; exact lt_irrefl 0 hY_pos
    rw [Real.log_mul ha_ne hb_ne] at hlogY
    have hmul := mul_le_mul_of_nonneg_left hlogY hSc_pos.le
    rw [mul_add, ← hterm1, ← hterm2] at hmul
    linarith
  linarith

/-- **Theorem 3 (repaired data-dependent split priors, `1 - δ` probability form,
`theo:data-dependent_kl`, `main.tex:815-823`)**: with probability at least `1 - δ` over
`S ∼ D^m`, every pair `(Q₁, Q₂)` with finite KL divergences satisfies the Markov-kernel bound. -/
theorem dataDependent_pacBayes_kl_cross_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ₁ : H₁ → Z → ℝ} {ℓ₂ : H₂ → Z → ℝ}
    (hℓ₁ : Measurable (Function.uncurry ℓ₁)) (hℓ₂ : Measurable (Function.uncurry ℓ₂))
    (hℓ₁01 : ∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) (hℓ₂01 : ∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    (P₁ : Kernel (Fin j → Z) H₁) [IsMarkovKernel P₁]
    (P₂ : Kernel (Fin (m - j) → Z) H₂) [IsMarkovKernel P₂]
    {δ α : ℝ} (hδ : 0 < δ) (hα : α ∈ Icc (0 : ℝ) 1) :
    let c₁ : ℝ := α / (m - j : ℕ)
    let c₂ : ℝ := (1 - α) / j
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ (Q₁ : Measure H₁) (Q₂ : Measure H₂),
        IsProbabilityMeasure Q₁ → IsProbabilityMeasure Q₂ →
        klDiv Q₁ (P₁ (sampleFirst hjm.le S)) ≠ ⊤ →
        klDiv Q₂ (P₂ (sampleSecond hjm.le S)) ≠ ⊤ →
        binaryKL
          (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁) +
            (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂))
          (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂) ≤
          c₁ * (klDiv Q₁ (P₁ (sampleFirst hjm.le S))).toReal +
            c₂ * (klDiv Q₂ (P₂ (sampleSecond hjm.le S))).toReal +
            c₁ * Real.log (2 * √((m - j : ℕ) : ℝ)) + c₂ * Real.log (2 * √(j : ℝ)) +
            (c₁ + c₂) * Real.log (1 / δ)} := by
  intro c₁ c₂
  have hge := prob_compl_ge_one_sub_of_le (μ := Measure.pi (fun _ : Fin m => D)) hδ.le
    (dataDependent_pacBayes_kl_cross (D := D) hℓ₁ hℓ₂ hℓ₁01 hℓ₂01 hj0 hjm P₁ P₂ hδ hα)
  refine hge.trans (measure_mono fun S hS Q₁ Q₂ hQ₁ hQ₂ hQP₁ hQP₂ => ?_)
  by_contra hnot
  exact hS ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, lt_of_not_ge hnot⟩

/-- **Theorem 3 (proportional split weight `α = (m - j) / m`, data-dependent split priors,
`theo:data-dependent_kl`, `main.tex:815-823`)**: specialization of
`dataDependent_pacBayes_kl_cross` yielding `((KL(Q₁ ‖ P₁(S_{≤j})) + KL(Q₂ ‖ P₂(S_{>j})) +
log(4√(j(m - j)) / δ²)) / m)`. -/
theorem dataDependent_pacBayes_kl_cross_proportional {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ₁ : H₁ → Z → ℝ} {ℓ₂ : H₂ → Z → ℝ}
    (hℓ₁ : Measurable (Function.uncurry ℓ₁)) (hℓ₂ : Measurable (Function.uncurry ℓ₂))
    (hℓ₁01 : ∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) (hℓ₂01 : ∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    (P₁ : Kernel (Fin j → Z) H₁) [IsMarkovKernel P₁]
    (P₂ : Kernel (Fin (m - j) → Z) H₂) [IsMarkovKernel P₂] {δ : ℝ} (hδ : 0 < δ) :
    let α : ℝ := ((m - j : ℕ) : ℝ) / m
    Measure.pi (fun _ : Fin m => D) {S | ∃ (Q₁ : Measure H₁) (Q₂ : Measure H₂),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      klDiv Q₁ (P₁ (sampleFirst hjm.le S)) ≠ ⊤ ∧ klDiv Q₂ (P₂ (sampleSecond hjm.le S)) ≠ ⊤ ∧
      ((klDiv Q₁ (P₁ (sampleFirst hjm.le S))).toReal +
        (klDiv Q₂ (P₂ (sampleSecond hjm.le S))).toReal +
        Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ ^ 2)) / m <
        binaryKL
          (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁) +
            (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂))
          (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂)} ≤
      ENNReal.ofReal δ := by
  intro α
  have hm0 : 0 < m := hj0.trans hjm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hjR : (0 : ℝ) < j := Nat.cast_pos.2 hj0
  have hmjR : (0 : ℝ) < (m - j : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hjm)
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
    (div_le_one hmR).mpr (by exact_mod_cast Nat.sub_le m j)⟩
  have h1sub : 1 - α = (j : ℝ) / m := by
    simp only [α]; rw [Nat.cast_sub hjm.le]; field_simp [hmR.ne']; ring
  have hc1 : α / ((m - j : ℕ) : ℝ) = 1 / (m : ℝ) := by
    simp only [α]; field_simp [hmR.ne', hmjR.ne']
  have hc2 : (1 - α) / (j : ℝ) = 1 / (m : ℝ) := by
    rw [h1sub]; field_simp [hmR.ne', hjR.ne']
  have hlog_eq : (1 / (m : ℝ)) * Real.log (2 * √((m - j : ℕ) : ℝ)) +
      (1 / (m : ℝ)) * Real.log (2 * √(j : ℝ)) + (1 / (m : ℝ) + 1 / (m : ℝ)) * Real.log (1 / δ) =
      Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ ^ 2) / m := by
    have hprod : (2 * √((m - j : ℕ) : ℝ)) * (2 * √(j : ℝ)) * ((1 / δ) ^ 2) =
        4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ ^ 2 := by
      rw [Real.sqrt_mul hjR.le]; ring
    have hlog_prod : Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ ^ 2) =
        Real.log (2 * √((m - j : ℕ) : ℝ)) + Real.log (2 * √(j : ℝ)) +
          2 * Real.log (1 / δ) := by
      rw [← hprod, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rw [hlog_prod]
    ring
  have hgen := dataDependent_pacBayes_kl_cross (D := D) hℓ₁ hℓ₂ hℓ₁01 hℓ₂01 hj0 hjm P₁ P₂ hδ hα
  refine (measure_mono fun S hS => ?_).trans hgen
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, hlt⟩ := hS
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, ?_⟩
  simp only [hc1, hc2]
  have hrhs : ((klDiv Q₁ (P₁ (sampleFirst hjm.le S))).toReal +
        (klDiv Q₂ (P₂ (sampleSecond hjm.le S))).toReal +
        Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ ^ 2)) / m =
      (1 / (m : ℝ)) * (klDiv Q₁ (P₁ (sampleFirst hjm.le S))).toReal +
        (1 / (m : ℝ)) * (klDiv Q₂ (P₂ (sampleSecond hjm.le S))).toReal +
        ((1 / (m : ℝ)) * Real.log (2 * √((m - j : ℕ) : ℝ)) +
        (1 / (m : ℝ)) * Real.log (2 * √(j : ℝ)) +
        (1 / (m : ℝ) + 1 / (m : ℝ)) * Real.log (1 / δ)) := by
    rw [hlog_eq]; ring
  linarith

/-- **Theorem 3 (proportional split weight `α = (m - j) / m`, data-dependent split priors,
`1 - δ` form, `theo:data-dependent_kl`, `main.tex:815-823`)**: with probability at least
`1 - δ`. -/
theorem dataDependent_pacBayes_kl_cross_proportional_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ₁ : H₁ → Z → ℝ} {ℓ₂ : H₂ → Z → ℝ}
    (hℓ₁ : Measurable (Function.uncurry ℓ₁)) (hℓ₂ : Measurable (Function.uncurry ℓ₂))
    (hℓ₁01 : ∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) (hℓ₂01 : ∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    (P₁ : Kernel (Fin j → Z) H₁) [IsMarkovKernel P₁]
    (P₂ : Kernel (Fin (m - j) → Z) H₂) [IsMarkovKernel P₂] {δ : ℝ} (hδ : 0 < δ) :
    let α : ℝ := ((m - j : ℕ) : ℝ) / m
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ (Q₁ : Measure H₁) (Q₂ : Measure H₂),
        IsProbabilityMeasure Q₁ → IsProbabilityMeasure Q₂ →
        klDiv Q₁ (P₁ (sampleFirst hjm.le S)) ≠ ⊤ →
        klDiv Q₂ (P₂ (sampleSecond hjm.le S)) ≠ ⊤ →
        binaryKL
          (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hjm.le S) h ∂Q₁) +
            (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hjm.le S) h ∂Q₂))
          (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂) ≤
          ((klDiv Q₁ (P₁ (sampleFirst hjm.le S))).toReal +
            (klDiv Q₂ (P₂ (sampleSecond hjm.le S))).toReal +
            Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ ^ 2)) / m} := by
  intro α
  have hge := prob_compl_ge_one_sub_of_le (μ := Measure.pi (fun _ : Fin m => D)) hδ.le
    (dataDependent_pacBayes_kl_cross_proportional (D := D) hℓ₁ hℓ₂ hℓ₁01 hℓ₂01 hj0 hjm P₁ P₂ hδ)
  refine hge.trans (measure_mono fun S hS Q₁ Q₂ hQ₁ hQ₂ hQP₁ hQP₂ => ?_)
  by_contra hnot
  exact hS ⟨Q₁, Q₂, hQ₁, hQ₂, hQP₁, hQP₂, lt_of_not_ge hnot⟩

/-- Counterexample 1 to the literal statement of Theorem 3 (`theo:data-dependent_kl`,
`main.tex:817-823`): even with singleton hypothesis sets (`KL = 0`), taking `m = 5`, `j = 4`
(`m - j = 1`), `α = 1`, `δ = 1 / 2`, and a `Bernoulli(1 / 2)` loss gives
`binaryKL (L_{S_{>4}}) (1 / 2) = log 2` on every sample, whereas the printed RHS at
`main.tex:821` is `(1 / 5) * log(4√(4 · 1) / (1 / 2)) = (4 / 5) * log 2 < log 2`. Thus the
printed inequality fails with probability `1` (`> 1 / 2 = δ`). -/
theorem dataDependent_pacBayes_kl_literal_counterexample_denom :
    ∃ (D : Measure Bool) (_ : IsProbabilityMeasure D)
      (ℓ₁ ℓ₂ : Unit → Bool → ℝ)
      (P₁ P₂ : Measure Unit) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (m j : ℕ) (hj : j < m) (δ α : ℝ),
      0 < j ∧ δ ∈ Ioc (0 : ℝ) 1 ∧ α ∈ Icc (0 : ℝ) 1 ∧
      Measurable (Function.uncurry ℓ₁) ∧ Measurable (Function.uncurry ℓ₂) ∧
      (∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) ∧ (∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1) ∧
      ENNReal.ofReal δ < Measure.pi (fun _ : Fin m => D)
        {S | ∃ (Q₁ Q₂ : Measure Unit), IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
          klDiv Q₁ P₁ ≠ ⊤ ∧ klDiv Q₂ P₂ ≠ ⊤ ∧
          α * (klDiv Q₂ P₂).toReal / j + (1 - α) * (klDiv Q₁ P₁).toReal / (m - j : ℕ) +
            Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ) / m <
            binaryKL
              (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hj.le S) h ∂Q₁) +
                (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hj.le S) h ∂Q₂))
              (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂)} := by
  let D : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hD : IsProbabilityMeasure D := ⟨by
    simp only [D, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1⟩
  let ℓ : Unit → Bool → ℝ := fun _ z => if z then 1 else 0
  let P : Measure Unit := Measure.dirac ()
  have hrisk : deterministicRisk ℓ D () = 1 / 2 := by
    rw [deterministicRisk_eq_integral]
    rw [show D = (1 / 2 : ℝ≥0∞) • Measure.dirac false +
        (1 / 2 : ℝ≥0∞) • Measure.dirac true from rfl,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ℓ]
  refine ⟨D, hD, ℓ, ℓ, P, P, inferInstance, inferInstance, 5, 4, by omega, 1 / 2, 1,
    by omega, by norm_num, by norm_num, measurable_of_countable _, measurable_of_countable _,
    fun _ z => by cases z <;> norm_num [ℓ], fun _ z => by cases z <;> norm_num [ℓ], ?_⟩
  have huniv : {S : Fin 5 → Bool | ∃ (Q₁ Q₂ : Measure Unit),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      klDiv Q₁ P ≠ ⊤ ∧ klDiv Q₂ P ≠ ⊤ ∧
      1 * (klDiv Q₂ P).toReal / (4 : ℕ) + (1 - 1) * (klDiv Q₁ P).toReal / (5 - 4 : ℕ) +
        Real.log (4 * √(((4 : ℕ) : ℝ) * (((5 - 4 : ℕ) : ℝ))) / (1 / 2)) / (5 : ℕ) <
        binaryKL
          (1 * (∫ h, empiricalRisk ℓ (sampleSecond (by omega : 4 ≤ 5) S) h ∂Q₁) +
            (1 - 1) * (∫ h, empiricalRisk ℓ (sampleFirst (by omega : 4 ≤ 5) S) h ∂Q₂))
          (1 * stochasticRisk ℓ D Q₁ + (1 - 1) * stochasticRisk ℓ D Q₂)} = Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨P, P, inferInstance, inferInstance, by simp, by simp, ?_⟩
    simp only [klDiv_self, ENNReal.toReal_zero, mul_zero, zero_div, sub_self, zero_mul, add_zero,
      zero_add, one_mul, stochasticRisk_eq_integral, P, integral_dirac, hrisk]
    have hemp_val : empiricalRisk ℓ (sampleSecond (by omega : 4 ≤ 5) S) () =
        if S ⟨4, by omega⟩ then 1 else 0 := by
      simp [empiricalRisk_eq_sum_div, sampleSecond, ℓ]
    have hkl_val : binaryKL (empiricalRisk ℓ (sampleSecond (by omega : 4 ≤ 5) S) ()) (1 / 2) =
        Real.log 2 := by
      rw [hemp_val, binaryKL_eq_mul_log (by norm_num) (by norm_num)]
      cases S ⟨4, by omega⟩ <;> norm_num [Real.log_inv]
    have harg : (4 : ℝ) * √(((4 : ℕ) : ℝ) * (((5 - 4 : ℕ) : ℝ))) / (1 / 2) = (2 : ℝ) ^ 4 := by
      norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hkl_val, harg, Real.log_pow]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num; linarith
  rw [huniv, measure_univ, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)

private theorem isProbabilityMeasure_sum_dirac {n : ℕ} [NeZero n] :
    IsProbabilityMeasure (Measure.sum fun z : Fin n => ((n : ℝ≥0∞)⁻¹) • Measure.dirac z) := ⟨by
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne n)) (ENNReal.natCast_ne_top n)⟩

private theorem integral_sum_dirac_const {n : ℕ} (c : ℝ≥0∞) (hc : c ≠ ⊤) (g : Fin n → ℝ) :
    ∫ z, g z ∂(Measure.sum fun z : Fin n => c • Measure.dirac z) =
      ∑ z : Fin n, c.toReal * g z := by
  have hsum : ∀ s : Finset (Fin n),
      Integrable g (∑ z ∈ s, c • Measure.dirac z) ∧
      ∫ z, g z ∂(∑ z ∈ s, c • Measure.dirac z) = ∑ z ∈ s, c.toReal * g z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_int : Integrable g (c • Measure.dirac a) :=
        (integrable_dirac (by simp)).smul_measure hc
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨ha_int.add_measure ih.1, ?_⟩
      rw [integral_add_measure ha_int ih.1, integral_smul_measure, integral_dirac, ih.2]
      simp [smul_eq_mul]
  rw [Measure.sum_fintype, (hsum Finset.univ).2]

/-- Counterexample 2 to the literal statement of Theorem 3 (`theo:data-dependent_kl`,
`main.tex:817-823`): even on a balanced split `m = 2, j = 1` (`j = m - j = 1`), taking `α = 1`,
`δ = 1 / 2`, uniform distribution on `Z = Fin 4`, and `H₁ = Fin 4` with `ℓ₁(k, z) = 𝟙{z ≠ k}`,
the swapped KL coefficients at `main.tex:821` give coefficient `1 - α = 0` to
`KL(Q_{≤ 1} ‖ P_{≤ 1})`. Choosing `Q_{≤ 1} = δ_{S_1}` yields `binaryKL 0 (3 / 4) = 2 log 2` on every
sample while the printed RHS is `(1 / 2) log 8 = (3 / 2) log 2 < 2 log 2`, failing with probability
`1 > 1 / 2`. -/
theorem dataDependent_pacBayes_kl_literal_counterexample_swapped_kl :
    ∃ (D : Measure (Fin 4)) (_ : IsProbabilityMeasure D)
      (ℓ₁ : Fin 4 → Fin 4 → ℝ) (ℓ₂ : Unit → Fin 4 → ℝ)
      (P₁ : Measure (Fin 4)) (P₂ : Measure Unit)
      (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (m j : ℕ) (hj : j < m) (δ α : ℝ),
      0 < j ∧ 2 * j = m ∧ δ ∈ Ioc (0 : ℝ) 1 ∧ α ∈ Icc (0 : ℝ) 1 ∧
      Measurable (Function.uncurry ℓ₁) ∧ Measurable (Function.uncurry ℓ₂) ∧
      (∀ h z, ℓ₁ h z ∈ Icc (0 : ℝ) 1) ∧ (∀ h z, ℓ₂ h z ∈ Icc (0 : ℝ) 1) ∧
      ENNReal.ofReal δ < Measure.pi (fun _ : Fin m => D)
        {S | ∃ (Q₁ : Measure (Fin 4)) (Q₂ : Measure Unit),
          IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
          klDiv Q₁ P₁ ≠ ⊤ ∧ klDiv Q₂ P₂ ≠ ⊤ ∧
          α * (klDiv Q₂ P₂).toReal / j + (1 - α) * (klDiv Q₁ P₁).toReal / (m - j : ℕ) +
            Real.log (4 * √((j : ℝ) * ((m - j : ℕ) : ℝ)) / δ) / m <
            binaryKL
              (α * (∫ h, empiricalRisk ℓ₁ (sampleSecond hj.le S) h ∂Q₁) +
                (1 - α) * (∫ h, empiricalRisk ℓ₂ (sampleFirst hj.le S) h ∂Q₂))
              (α * stochasticRisk ℓ₁ D Q₁ + (1 - α) * stochasticRisk ℓ₂ D Q₂)} := by
  let unif : Measure (Fin 4) := Measure.sum fun z : Fin 4 => ((4 : ℝ≥0∞)⁻¹) • Measure.dirac z
  have hunif : IsProbabilityMeasure unif := isProbabilityMeasure_sum_dirac
  let ℓ₁ : Fin 4 → Fin 4 → ℝ := fun k z => if z = k then 0 else 1
  let ℓ₂ : Unit → Fin 4 → ℝ := fun _ _ => 0
  let P₂ : Measure Unit := Measure.dirac ()
  have hrisk₁ : ∀ k : Fin 4, deterministicRisk ℓ₁ unif k = 3 / 4 := fun k => by
    rw [deterministicRisk_eq_integral, integral_sum_dirac_const _ (by norm_num)]
    fin_cases k <;> norm_num [Fin.sum_univ_four, ℓ₁]
  have hatom : ∀ z : Fin 4, unif {z} ≠ 0 := fun z => by
    rw [Measure.sum_apply _ (measurableSet_singleton z), tsum_fintype]
    exact ne_of_gt (lt_of_lt_of_le (by simp) (Finset.single_le_sum (f := fun w : Fin 4 =>
      (((4 : ℝ≥0∞)⁻¹) • Measure.dirac w) {z}) (fun _ _ => zero_le) (Finset.mem_univ z)))
  refine ⟨unif, hunif, ℓ₁, ℓ₂, unif, P₂, hunif, inferInstance, 2, 1, by omega, 1 / 2, 1,
    by omega, by omega, by norm_num, by norm_num, measurable_of_countable _,
    measurable_of_countable _, fun _ _ => by dsimp [ℓ₁]; split_ifs <;> norm_num,
    fun _ _ => by norm_num [ℓ₂], ?_⟩
  have huniv : {S : Fin 2 → Fin 4 | ∃ (Q₁ : Measure (Fin 4)) (Q₂ : Measure Unit),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      klDiv Q₁ unif ≠ ⊤ ∧ klDiv Q₂ P₂ ≠ ⊤ ∧
      1 * (klDiv Q₂ P₂).toReal / (1 : ℕ) + (1 - 1) * (klDiv Q₁ unif).toReal / (2 - 1 : ℕ) +
        Real.log (4 * √(((1 : ℕ) : ℝ) * (((2 - 1 : ℕ) : ℝ))) / (1 / 2)) / (2 : ℕ) <
        binaryKL
          (1 * (∫ h, empiricalRisk ℓ₁ (sampleSecond (by omega : 1 ≤ 2) S) h ∂Q₁) +
            (1 - 1) * (∫ h, empiricalRisk ℓ₂ (sampleFirst (by omega : 1 ≤ 2) S) h ∂Q₂))
          (1 * stochasticRisk ℓ₁ unif Q₁ + (1 - 1) * stochasticRisk ℓ₂ unif Q₂)} = Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    let z₁ : Fin 4 := S ⟨1, by omega⟩
    refine ⟨Measure.dirac z₁, P₂, inferInstance, inferInstance,
      klDiv_dirac_ne_top (hatom z₁), by simp, ?_⟩
    simp only [klDiv_self, ENNReal.toReal_zero, mul_zero, zero_div, sub_self, zero_mul, add_zero,
      zero_add, one_mul, stochasticRisk_eq_integral, integral_dirac, hrisk₁]
    have hemp0 : empiricalRisk ℓ₁ (sampleSecond (by omega : 1 ≤ 2) S) z₁ = 0 := by
      simp [empiricalRisk_eq_sum_div, sampleSecond, ℓ₁, z₁]
    rw [hemp0, binaryKL_eq_mul_log (by norm_num) (by norm_num)]
    have hlhs : (0 : ℝ) * Real.log (0 / (3 / 4)) + (1 - 0) * Real.log ((1 - 0) / (1 - 3 / 4)) =
        2 * Real.log 2 := by
      norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have harg : (4 : ℝ) * √(((1 : ℕ) : ℝ) * (((2 - 1 : ℕ) : ℝ))) / (1 / 2) = (2 : ℝ) ^ 3 := by
      norm_num
    rw [hlhs, harg, Real.log_pow]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num; linarith
  rw [huniv, measure_univ, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)

/-- Counterexample 3 to the literal statement of Theorem 3 (`theo:data-dependent_kl`,
`main.tex:815-823`): even on a balanced proportional split `m = 2, j = 1, α = 1 / 2 = (m - j) / m`
(where both the `1 / m` denominator and the `α / (1 - α)` weight swap vanish), data-dependent
priors `P₁(S_{≤ 1}) = δ_{S₀}` and `P₂(S_{> 1}) = δ_{S₁}` on `Z = Fin 16` with `ℓ(h, z) = 𝟙{h = z}`
and `δ = 1 / 32` violate `(1 / 2) log(4√(1 · 1) / δ) = (7 / 2) log 2` whenever `S₀ = S₁`
(giving `kl(1 ‖ 1/16) = 4 log 2` at `KL = 0`), which occurs with probability `1 / 16 > 1 / 32 = δ`.
This proves that `1 / δ²` in `dataDependent_pacBayes_kl_cross_proportional` cannot be sharpened
back to `1 / δ` for arbitrary data-dependent split priors. -/
theorem dataDependent_pacBayes_kl_literal_counterexample_data_dep :
    ∃ (D : Measure (Fin 16)) (_ : IsProbabilityMeasure D)
      (ℓ : Fin 16 → Fin 16 → ℝ)
      (P₁ : Kernel (Fin 1 → Fin 16) (Fin 16)) (_ : IsMarkovKernel P₁)
      (P₂ : Kernel (Fin 1 → Fin 16) (Fin 16)) (_ : IsMarkovKernel P₂)
      (δ : ℝ),
      δ ∈ Ioc (0 : ℝ) 1 ∧ Measurable (Function.uncurry ℓ) ∧
      (∀ h z, ℓ h z ∈ Icc (0 : ℝ) 1) ∧
      ENNReal.ofReal δ < Measure.pi (fun _ : Fin 2 => D)
        {S | ∃ (Q₁ Q₂ : Measure (Fin 16)),
          IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
          klDiv Q₁ (P₁ (sampleFirst (by omega : 1 ≤ 2) S)) ≠ ⊤ ∧
          klDiv Q₂ (P₂ (sampleSecond (by omega : 1 ≤ 2) S)) ≠ ⊤ ∧
          ((klDiv Q₁ (P₁ (sampleFirst (by omega : 1 ≤ 2) S))).toReal +
            (klDiv Q₂ (P₂ (sampleSecond (by omega : 1 ≤ 2) S))).toReal +
            Real.log (4 * √((1 : ℝ) * 1) / δ)) / (2 : ℕ) <
            binaryKL
              ((1 / 2 : ℝ) * (∫ h, empiricalRisk ℓ (sampleSecond (by omega : 1 ≤ 2) S) h ∂Q₁) +
                (1 - (1 / 2 : ℝ)) *
                  (∫ h, empiricalRisk ℓ (sampleFirst (by omega : 1 ≤ 2) S) h ∂Q₂))
              ((1 / 2 : ℝ) * stochasticRisk ℓ D Q₁ +
                (1 - (1 / 2 : ℝ)) * stochasticRisk ℓ D Q₂)} := by
  let unif : Measure (Fin 16) := Measure.sum fun z : Fin 16 => ((16 : ℝ≥0∞)⁻¹) • Measure.dirac z
  have hunif : IsProbabilityMeasure unif := isProbabilityMeasure_sum_dirac
  let ℓ : Fin 16 → Fin 16 → ℝ := fun h z => if z = h then 1 else 0
  let P : Kernel (Fin 1 → Fin 16) (Fin 16) :=
    Kernel.deterministic (fun S : Fin 1 → Fin 16 => S 0) (measurable_pi_apply 0)
  have hrisk : ∀ h : Fin 16, deterministicRisk ℓ unif h = 1 / 16 := fun h => by
    rw [deterministicRisk_eq_integral, integral_sum_dirac_const _ (by norm_num), ← Finset.mul_sum]
    have h1 : (∑ z : Fin 16, ℓ h z) = 1 := by simp [ℓ]
    rw [h1, mul_one]; norm_num
  refine ⟨unif, hunif, ℓ, P, inferInstance, P, inferInstance, 1 / 32, by norm_num,
    measurable_of_countable _, fun _ _ => by dsimp [ℓ]; split_ifs <;> norm_num, ?_⟩
  let diag : Set (Fin 2 → Fin 16) := {S | S 0 = S 1}
  have hsub : diag ⊆ {S : Fin 2 → Fin 16 | ∃ (Q₁ Q₂ : Measure (Fin 16)),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      klDiv Q₁ (P (sampleFirst (by omega : 1 ≤ 2) S)) ≠ ⊤ ∧
      klDiv Q₂ (P (sampleSecond (by omega : 1 ≤ 2) S)) ≠ ⊤ ∧
      ((klDiv Q₁ (P (sampleFirst (by omega : 1 ≤ 2) S))).toReal +
        (klDiv Q₂ (P (sampleSecond (by omega : 1 ≤ 2) S))).toReal +
        Real.log (4 * √((1 : ℝ) * 1) / (1 / 32))) / (2 : ℕ) <
        binaryKL
          ((1 / 2 : ℝ) * (∫ h, empiricalRisk ℓ (sampleSecond (by omega : 1 ≤ 2) S) h ∂Q₁) +
            (1 - (1 / 2 : ℝ)) *
              (∫ h, empiricalRisk ℓ (sampleFirst (by omega : 1 ≤ 2) S) h ∂Q₂))
          ((1 / 2 : ℝ) * stochasticRisk ℓ unif Q₁ +
            (1 - (1 / 2 : ℝ)) * stochasticRisk ℓ unif Q₂)} := by
    intro S hS
    simp only [diag, Set.mem_ofPred_eq] at hS
    refine ⟨Measure.dirac (S 0), Measure.dirac (S 1), inferInstance, inferInstance,
      by simp [P, Kernel.deterministic_apply, sampleFirst],
      by simp [P, Kernel.deterministic_apply, sampleSecond], ?_⟩
    have hP1 : P (sampleFirst (by omega : 1 ≤ 2) S) = Measure.dirac (S 0) := by
      simp [P, Kernel.deterministic_apply, sampleFirst]
    have hP2 : P (sampleSecond (by omega : 1 ≤ 2) S) = Measure.dirac (S 1) := by
      simp [P, Kernel.deterministic_apply, sampleSecond]
    rw [hP1, hP2, klDiv_self, klDiv_self]
    simp only [ENNReal.toReal_zero, add_zero, zero_add, stochasticRisk_eq_integral,
      integral_dirac, hrisk]
    have hemp1 : empiricalRisk ℓ (sampleSecond (by omega : 1 ≤ 2) S) (S 0) = 1 := by
      simp [empiricalRisk_eq_sum_div, sampleSecond, ℓ, hS]
    have hemp2 : empiricalRisk ℓ (sampleFirst (by omega : 1 ≤ 2) S) (S 1) = 1 := by
      simp [empiricalRisk_eq_sum_div, sampleFirst, ℓ, hS]
    rw [hemp1, hemp2]
    have hkl : binaryKL ((1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 1)
        ((1 / 2 : ℝ) * (1 / 16) + (1 - 1 / 2) * (1 / 16)) = 4 * Real.log 2 := by
      rw [show (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 1 = 1 by norm_num,
        show (1 / 2 : ℝ) * (1 / 16) + (1 - 1 / 2) * (1 / 16) = 1 / 16 by norm_num,
        binaryKL_eq_mul_log (by norm_num) (by norm_num)]
      norm_num; rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have harg : (4 : ℝ) * √((1 : ℝ) * 1) / (1 / 32) = (2 : ℝ) ^ 7 := by norm_num
    rw [hkl, harg, Real.log_pow]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num; linarith
  have hdiag_meas : Measure.pi (fun _ : Fin 2 => unif) diag = (16 : ℝ≥0∞)⁻¹ := by
    have hdiag_eq : diag = ⋃ z : Fin 16, Set.univ.pi (fun _ : Fin 2 => ({z} : Set (Fin 16))) := by
      ext S
      simp only [diag, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi, Set.mem_univ,
        Set.mem_singleton_iff, forall_true_left]
      exact ⟨fun h => ⟨S 0, fun i => by fin_cases i; exacts [rfl, h.symm]⟩,
        fun ⟨z, hz⟩ => by rw [hz 0, hz 1]⟩
    have hdisj : Pairwise fun z₁ z₂ : Fin 16 =>
        Disjoint (Set.univ.pi fun _ : Fin 2 => ({z₁} : Set (Fin 16)))
          (Set.univ.pi fun _ : Fin 2 => ({z₂} : Set (Fin 16))) := fun z₁ z₂ hne =>
      Set.disjoint_left.2 fun S h1 h2 =>
        hne ((h1 0 (Set.mem_univ _)).symm.trans (h2 0 (Set.mem_univ _)))
    have hsing : ∀ z : Fin 16, unif {z} = (16 : ℝ≥0∞)⁻¹ := fun z => by
      rw [Measure.sum_apply _ (measurableSet_singleton z), tsum_fintype]
      simp [Measure.dirac_apply' _ (measurableSet_singleton z), Pi.single_apply]
    rw [hdiag_eq, measure_iUnion hdisj fun z => MeasurableSet.univ_pi fun _ =>
      measurableSet_singleton z, tsum_fintype]
    simp only [Measure.pi_pi, hsing, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, nsmul_eq_mul]
    rw [sq, ← mul_assoc, show ((16 : ℕ) : ℝ≥0∞) = 16 by norm_num,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hlt_enn : ENNReal.ofReal (1 / 32 : ℝ) < (16 : ℝ≥0∞)⁻¹ := by
    have h16 : (16 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 16 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; norm_num
    exact h16 ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact hlt_enn.trans_le (hdiag_meas ▸ measure_mono hsub)

end CrossBoundingPACBayes

end Papers.arxiv_2510_25569
