module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Beiglböck, Markus Zona, "Pinsker's
   inequality for adapted total variation", arXiv:2506.22106, https://arxiv.org/abs/2506.22106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import PaperLib.MeasureTheory.Measure.Lattice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Tightness of Pinsker's and Adapted Pinsker's Inequalities

This module constructs and analyzes the binary Bernoulli and product-space witnesses showing that
the constant `√n * √(2 * H(μ | ν))` in the adapted Pinsker inequality is sharp for every `n ≥ 1`.

## Main declarations

- **Binary witness on `Bool`**:
  - `tightBernoulliRef`, `tightBernoulli`: the symmetric reference law
    `(1 / 2) • δ_false + (1 / 2) • δ_true` and perturbation
    `(1 / 2 + ε) • δ_false + (1 / 2 - ε) • δ_true`.
  - `tvDist_tightBernoulli`, `etvDist_tightBernoulli`: exact total variation `2 * ε` for
    `ε ∈ [0, 1 / 2]`.
  - `klDiv_tightBernoulli`, `toReal_klDiv_tightBernoulli`: exact relative entropy formula
    `(1 / 2 + ε) * log (1 + 2 * ε) + (1 / 2 - ε) * log (1 - 2 * ε)`.
  - `two_mul_sq_le_toReal_klDiv_tightBernoulli`, `toReal_klDiv_tightBernoulli_le_div`,
    `tendsto_toReal_klDiv_tightBernoulli_div_sq`, `tendsto_tvDist_sq_div_klDiv_tightBernoulli`:
    second-order Cauchy mean-value bounds and the asymptotic limit `TV^2 / H → 2` as `ε → 0⁺`.
- **Product witness on `Fin n → Bool`**:
  - `tightProductMeasure`, `klDiv_tightProductMeasure`, `toReal_klDiv_tightProductMeasure`:
    product measure `ρ^{⊗ n}` and its `n`-fold relative-entropy tensorization.
  - `inf_univ_eq_ofReal_one_sub_half_tvDist`, `tightBernoulli_inf_tightBernoulliRef_univ`,
    `tightIteratedTVSum_eq`, `tightIteratedETVSum_eq`: meet mass `1 - ε` and closed-form
    iterated TV sum `2 - 2 * (1 - ε)^n`.
  - `tendsto_tightProduct_ratio`, `tendsto_tightProduct_ratio_productKL`: the `n`-period
    asymptotic tightness limit `(2 - 2 * (1 - ε)^n)^2 / (n * H(μ^{⊗ n} | ν^{⊗ n})) → 2`.
- **General-space witness with half-measure events**:
  - `tightHalfEventMeasure`, `etvDist_tightHalfEventMeasure`, `tvDist_tightHalfEventMeasure`,
    `tightHalfEventMeasure_inf_univ`, `klDiv_tightHalfEventMeasure`,
    `klDiv_pi_tightHalfEventMeasure`, `tendsto_tightHalfEvent_ratio`: extension to arbitrary
    product spaces where each factor admits a measurable event of measure `1 / 2`.

## Source correspondence

- `\label{tightpinsker}` in `Main.tex`:
  `tightBernoulliRef`, `tightBernoulli`, `tvDist_tightBernoulli`, `klDiv_tightBernoulli`,
  `toReal_klDiv_tightBernoulli`, `tendsto_tvDist_sq_div_klDiv_tightBernoulli`.
- `\label{cor:PinskerTight}` in `Main.tex`:
  `tightProductMeasure`, `klDiv_tightProductMeasure`,
  `tightBernoulli_inf_tightBernoulliRef_univ`, `tightIteratedTVSum_eq`,
  `tightIteratedETVSum_eq`, `tendsto_tightProduct_ratio`,
  `tendsto_tightProduct_ratio_productKL`, `tightHalfEventMeasure`,
  `klDiv_pi_tightHalfEventMeasure`, `tendsto_tightHalfEvent_ratio`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory InformationTheory Set Filter Topology Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_22106

private lemma inv_two_eq_ofReal : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-! ### 1. Binary Bernoulli witness on `Bool` -/

section BinaryWitness

/-- Symmetric Bernoulli reference measure `(1 / 2) • δ_false + (1 / 2) • δ_true` on `Bool`. -/
def tightBernoulliRef : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

/-- Definitional unfolding of `tightBernoulliRef`. -/
theorem tightBernoulliRef_def :
    tightBernoulliRef =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := by
  rfl

/-- Perturbed Bernoulli measure `(1 / 2 + ε) • δ_false + (1 / 2 - ε) • δ_true` on `Bool`. -/
def tightBernoulli (ε : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 / 2 + ε) • Measure.dirac false +
    ENNReal.ofReal (1 / 2 - ε) • Measure.dirac true

/-- Definitional unfolding of `tightBernoulli`. -/
theorem tightBernoulli_def (ε : ℝ) :
    tightBernoulli ε =
      ENNReal.ofReal (1 / 2 + ε) • Measure.dirac false +
        ENNReal.ofReal (1 / 2 - ε) • Measure.dirac true := by
  rfl

@[simp]
theorem tightBernoulliRef_singleton (b : Bool) : tightBernoulliRef {b} = 2⁻¹ := by
  cases b <;> simp [tightBernoulliRef_def]

@[simp]
theorem tightBernoulliRef_real_singleton (b : Bool) : tightBernoulliRef.real {b} = 1 / 2 := by
  rw [measureReal_def, tightBernoulliRef_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Total mass of `tightBernoulliRef` is `1`. -/
theorem tightBernoulliRef_univ : tightBernoulliRef univ = 1 := by
  simp [tightBernoulliRef_def, ENNReal.inv_two_add_inv_two]

/-- Probability-measure instance for `tightBernoulliRef`. -/
instance instIsProbabilityMeasureTightBernoulliRef :
    IsProbabilityMeasure tightBernoulliRef :=
  ⟨tightBernoulliRef_univ⟩

@[simp]
theorem tightBernoulli_false (ε : ℝ) :
    tightBernoulli ε {false} = ENNReal.ofReal (1 / 2 + ε) := by
  simp [tightBernoulli_def]

@[simp]
theorem tightBernoulli_true (ε : ℝ) :
    tightBernoulli ε {true} = ENNReal.ofReal (1 / 2 - ε) := by
  simp [tightBernoulli_def]

/-- Real measure of `{false}` under `tightBernoulli ε` for `-1 / 2 ≤ ε`. -/
theorem tightBernoulli_real_false {ε : ℝ} (hε : -(1 / 2 : ℝ) ≤ ε) :
    (tightBernoulli ε).real {false} = 1 / 2 + ε := by
  rw [measureReal_def, tightBernoulli_false, ENNReal.toReal_ofReal (by linarith)]

/-- Real measure of `{true}` under `tightBernoulli ε` for `ε ≤ 1 / 2`. -/
theorem tightBernoulli_real_true {ε : ℝ} (hε : ε ≤ 1 / 2) :
    (tightBernoulli ε).real {true} = 1 / 2 - ε := by
  rw [measureReal_def, tightBernoulli_true, ENNReal.toReal_ofReal (by linarith)]

/-- Finite-measure instance for `tightBernoulli ε` for all `ε : ℝ`. -/
instance instIsFiniteMeasureTightBernoulli (ε : ℝ) :
    IsFiniteMeasure (tightBernoulli ε) := by
  refine ⟨?_⟩
  simp [tightBernoulli_def, ENNReal.add_lt_top]

/-- Total mass of `tightBernoulli ε` equals `1` whenever `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem tightBernoulli_univ {ε : ℝ} (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    tightBernoulli ε univ = 1 := by
  rw [tightBernoulli_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  norm_num

/-- `tightBernoulli ε` is a probability measure whenever `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem isProbabilityMeasure_tightBernoulli {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    IsProbabilityMeasure (tightBernoulli ε) :=
  ⟨tightBernoulli_univ hε0 hε1⟩

/-- `tightBernoulli ε` is a probability measure for `ε ∈ [0, 1 / 2]`. -/
theorem isProbabilityMeasure_tightBernoulli_of_mem_Icc {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    IsProbabilityMeasure (tightBernoulli ε) :=
  isProbabilityMeasure_tightBernoulli (by linarith [hε.1]) hε.2

/-- `tightBernoulli ε` is a probability measure for `ε ∈ (0, 1 / 2)`. -/
theorem isProbabilityMeasure_tightBernoulli_of_mem_Ioo {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsProbabilityMeasure (tightBernoulli ε) :=
  isProbabilityMeasure_tightBernoulli (by linarith [hε.1]) hε.2.le

/-- Total variation distance between `tightBernoulli ε` and `tightBernoulliRef` equals
`2 * |ε|` for `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem tvDist_tightBernoulli_of_abs_le {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    tvDist (tightBernoulli ε) tightBernoulliRef = 2 * |ε| := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool,
    tightBernoulli_real_true hε1, tightBernoulli_real_false hε0,
    tightBernoulliRef_real_singleton, tightBernoulliRef_real_singleton]
  have h1 : |1 / 2 - ε - 1 / 2| = |ε| := by
    rw [show (1 / 2 : ℝ) - ε - 1 / 2 = -ε by ring, abs_neg]
  have h2 : |1 / 2 + ε - 1 / 2| = |ε| := by
    rw [show (1 / 2 : ℝ) + ε - 1 / 2 = ε by ring]
  rw [h1, h2]
  ring

/-- Total variation distance between `tightBernoulli ε` and `tightBernoulliRef` equals
`2 * ε` for `ε ∈ [0, 1 / 2]`. -/
theorem tvDist_tightBernoulli {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    tvDist (tightBernoulli ε) tightBernoulliRef = 2 * ε := by
  rw [tvDist_tightBernoulli_of_abs_le (by linarith [hε.1]) hε.2, abs_of_nonneg hε.1]

/-- Extended total variation distance between `tightBernoulli ε` and `tightBernoulliRef`
equals `ENNReal.ofReal (2 * ε)` for `ε ∈ [0, 1 / 2]`. -/
theorem etvDist_tightBernoulli {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    etvDist (tightBernoulli ε) tightBernoulliRef = ENNReal.ofReal (2 * ε) := by
  rw [← ofReal_tvDist, tvDist_tightBernoulli hε]

private lemma bernoulliKLReal_eq_half_klFun (ε : ℝ) :
    (1 / 2 + ε) * Real.log (1 + 2 * ε) + (1 / 2 - ε) * Real.log (1 - 2 * ε) =
      (1 / 2) * klFun (1 + 2 * ε) + (1 / 2) * klFun (1 - 2 * ε) := by
  simp only [klFun_apply]
  ring

private lemma bernoulliKLReal_nonneg {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    0 ≤ (1 / 2 + ε) * Real.log (1 + 2 * ε) + (1 / 2 - ε) * Real.log (1 - 2 * ε) := by
  rw [bernoulliKLReal_eq_half_klFun]
  exact add_nonneg
    (mul_nonneg (by norm_num) (klFun_nonneg (by linarith)))
    (mul_nonneg (by norm_num) (klFun_nonneg (by linarith)))

/-- Exact extended relative entropy formula for `tightBernoulli ε` with respect to
`tightBernoulliRef` for `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem klDiv_tightBernoulli {ε : ℝ} (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    klDiv (tightBernoulli ε) tightBernoulliRef =
      ENNReal.ofReal
        ((1 / 2 + ε) * Real.log (1 + 2 * ε) + (1 / 2 - ε) * Real.log (1 - 2 * ε)) := by
  have hprob : IsProbabilityMeasure (tightBernoulli ε) :=
    isProbabilityMeasure_tightBernoulli hε0 hε1
  have hν : ∀ b : Bool, tightBernoulliRef {b} ≠ 0 := by
    intro b
    simp [tightBernoulliRef_singleton]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν, Fintype.sum_bool,
    probReal_univ, probReal_univ, tightBernoulli_real_true hε1,
    tightBernoulli_real_false hε0, tightBernoulliRef_real_singleton,
    tightBernoulliRef_real_singleton]
  have h1 : (1 / 2 + ε) / (1 / 2 : ℝ) = 1 + 2 * ε := by ring
  have h2 : (1 / 2 - ε) / (1 / 2 : ℝ) = 1 - 2 * ε := by ring
  rw [h1, h2]
  congr 1
  ring

/-- Finiteness of `klDiv (tightBernoulli ε) tightBernoulliRef` for `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem klDiv_tightBernoulli_ne_top {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    klDiv (tightBernoulli ε) tightBernoulliRef ≠ ⊤ := by
  rw [klDiv_tightBernoulli hε0 hε1]
  exact ENNReal.ofReal_ne_top

/-- Exact real-valued relative entropy formula for `tightBernoulli ε` with respect to
`tightBernoulliRef` for `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem toReal_klDiv_tightBernoulli {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (klDiv (tightBernoulli ε) tightBernoulliRef).toReal =
      (1 / 2 + ε) * Real.log (1 + 2 * ε) + (1 / 2 - ε) * Real.log (1 - 2 * ε) := by
  rw [klDiv_tightBernoulli hε0 hε1, ENNReal.toReal_ofReal (bernoulliKLReal_nonneg hε0 hε1)]

private def bernoulliKLFun (x : ℝ) : ℝ :=
  (1 / 2 + x) * Real.log (1 + 2 * x) + (1 / 2 - x) * Real.log (1 - 2 * x)

private def bernoulliKLDeriv (x : ℝ) : ℝ :=
  Real.log (1 + 2 * x) - Real.log (1 - 2 * x)

private def bernoulliKLSecondDeriv (x : ℝ) : ℝ :=
  4 / (1 - 4 * x ^ 2)

private lemma hasDerivAt_one_add_two_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x :=
  (((hasDerivAt_id x).const_mul 2).const_add 1).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_two_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x :=
  (((hasDerivAt_id x).const_mul 2).const_sub 1).congr_deriv (by ring)

private lemma hasDerivAt_bernoulliKLFun {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivAt bernoulliKLFun (bernoulliKLDeriv x) x := by
  have hp : 1 + 2 * x ≠ 0 := by linarith [hx.1]
  have hm : 1 - 2 * x ≠ 0 := by linarith [hx.2]
  have ha1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t) 1 x :=
    (hasDerivAt_id x).const_add (1 / 2)
  have ha2 : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t) (-1) x :=
    (hasDerivAt_id x).const_sub (1 / 2)
  have hl1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x :=
    (hasDerivAt_one_add_two_mul x).log hp
  have hl2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - 2 * t)) ((-2) / (1 - 2 * x)) x :=
    (hasDerivAt_one_sub_two_mul x).log hm
  refine ((ha1.mul hl1).add (ha2.mul hl2)).congr_deriv ?_
  simp only [bernoulliKLDeriv]
  field_simp [hp, hm]
  ring

private lemma hasDerivAt_bernoulliKLDeriv {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivAt bernoulliKLDeriv (bernoulliKLSecondDeriv x) x := by
  have hp : 1 + 2 * x ≠ 0 := by linarith [hx.1]
  have hm : 1 - 2 * x ≠ 0 := by linarith [hx.2]
  have hl1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x :=
    (hasDerivAt_one_add_two_mul x).log hp
  have hl2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - 2 * t)) ((-2) / (1 - 2 * x)) x :=
    (hasDerivAt_one_sub_two_mul x).log hm
  refine (hl1.sub hl2).congr_deriv ?_
  rw [bernoulliKLSecondDeriv, show 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) by ring]
  field_simp [hp, hm]
  ring

private lemma exists_second_order_bernoulliKL {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ d ∈ Ioo (0 : ℝ) ε, bernoulliKLFun ε = 2 * ε ^ 2 / (1 - 4 * d ^ 2) := by
  have hsub : ∀ {b : ℝ}, b ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ x ∈ Icc (0 : ℝ) b, x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    intro b hb x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, hb.2]⟩
  have hfc : ContinuousOn bernoulliKLFun (Icc 0 ε) := fun x hx ↦
    (hasDerivAt_bernoulliKLFun (hsub hε x hx)).continuousAt.continuousWithinAt
  have hff' : ∀ x ∈ Ioo 0 ε, HasDerivAt bernoulliKLFun (bernoulliKLDeriv x) x := fun x hx ↦
    hasDerivAt_bernoulliKLFun ⟨by linarith [hx.1], hx.2.trans hε.2⟩
  have hgc : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Icc 0 ε) := (continuous_pow 2).continuousOn
  have hgg' : ∀ x ∈ Ioo 0 ε, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := fun x _ ↦ by
    simpa using (hasDerivAt_pow 2 x)
  obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope bernoulliKLFun bernoulliKLDeriv
    hε.1 hfc hff' (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x) hgc hgg'
  have hc_mem : c ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hc.1, hc.2.trans hε.2⟩
  have hf'c : ContinuousOn bernoulliKLDeriv (Icc 0 c) := fun x hx ↦
    (hasDerivAt_bernoulliKLDeriv (hsub hc_mem x hx)).continuousAt.continuousWithinAt
  have hf'f'' : ∀ x ∈ Ioo 0 c, HasDerivAt bernoulliKLDeriv (bernoulliKLSecondDeriv x) x :=
    fun x hx ↦ hasDerivAt_bernoulliKLDeriv ⟨by linarith [hx.1], hx.2.trans hc_mem.2⟩
  have h2c : ContinuousOn (fun x : ℝ ↦ 2 * x) (Icc 0 c) :=
    (continuous_const.mul continuous_id).continuousOn
  have h2g' : ∀ x ∈ Ioo 0 c, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := fun x _ ↦ by
    simpa using (hasDerivAt_id x).const_mul 2
  obtain ⟨d, hd, hdc⟩ := exists_ratio_hasDerivAt_eq_ratio_slope bernoulliKLDeriv
    bernoulliKLSecondDeriv hc.1 hf'c hf'f'' (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) h2c h2g'
  have hf0 : bernoulliKLFun 0 = 0 := by simp [bernoulliKLFun]
  have hf'0 : bernoulliKLDeriv 0 = 0 := by simp [bernoulliKLDeriv]
  rw [hf0, sub_zero] at hce
  rw [hf'0, sub_zero] at hdc
  have hce' : ε ^ 2 * bernoulliKLDeriv c = bernoulliKLFun ε * (2 * c) := by
    simpa using hce
  have hdc' : 2 * c * bernoulliKLSecondDeriv d = bernoulliKLDeriv c * 2 := by
    simpa using hdc
  have hfc_eq : bernoulliKLDeriv c = c * bernoulliKLSecondDeriv d := by linarith
  have hc0 : c ≠ 0 := hc.1.ne'
  have hd_lt : d < 1 / 2 := (hd.2.trans hc.2).trans hε.2
  have hd_den : 1 - 4 * d ^ 2 ≠ 0 := by nlinarith [hd.1, hd_lt]
  refine ⟨d, ⟨hd.1, hd.2.trans hc.2⟩, ?_⟩
  have hmul : ε ^ 2 * (c * bernoulliKLSecondDeriv d) = bernoulliKLFun ε * (2 * c) := by
    rw [← hfc_eq]
    exact hce'
  have hcancel : bernoulliKLFun ε * 2 = ε ^ 2 * bernoulliKLSecondDeriv d := by
    apply mul_right_cancel₀ hc0
    linarith
  rw [bernoulliKLSecondDeriv] at hcancel
  field_simp [hd_den] at hcancel ⊢
  linarith

/-- Second-order Pinsker-tightness lower bound: for `ε ∈ (0, 1 / 2)`,
`2 * ε^2 ≤ (klDiv (tightBernoulli ε) tightBernoulliRef).toReal`. -/
theorem two_mul_sq_le_toReal_klDiv_tightBernoulli {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    2 * ε ^ 2 ≤ (klDiv (tightBernoulli ε) tightBernoulliRef).toReal := by
  rw [toReal_klDiv_tightBernoulli (by linarith [hε.1]) hε.2.le]
  obtain ⟨d, hd, hEq⟩ := exists_second_order_bernoulliKL hε
  change bernoulliKLFun ε = 2 * ε ^ 2 / (1 - 4 * d ^ 2) at hEq
  change 2 * ε ^ 2 ≤ bernoulliKLFun ε
  have hd_lt : d < 1 / 2 := hd.2.trans hε.2
  have hd_pos : 0 < 1 - 4 * d ^ 2 := by nlinarith [hd.1, hd_lt]
  have hd_le : 1 - 4 * d ^ 2 ≤ 1 := by nlinarith [hd.1]
  rw [hEq, le_div_iff₀ hd_pos]
  nlinarith [sq_nonneg ε]

/-- Second-order upper bound for the symmetric Bernoulli KL divergence: for `ε ∈ (0, 1 / 2)`,
`(klDiv (tightBernoulli ε) tightBernoulliRef).toReal ≤ 2 * ε^2 / (1 - 4 * ε^2)`. -/
theorem toReal_klDiv_tightBernoulli_le_div {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    (klDiv (tightBernoulli ε) tightBernoulliRef).toReal ≤ 2 * ε ^ 2 / (1 - 4 * ε ^ 2) := by
  rw [toReal_klDiv_tightBernoulli (by linarith [hε.1]) hε.2.le]
  obtain ⟨d, hd, hEq⟩ := exists_second_order_bernoulliKL hε
  change bernoulliKLFun ε = 2 * ε ^ 2 / (1 - 4 * d ^ 2) at hEq
  change bernoulliKLFun ε ≤ 2 * ε ^ 2 / (1 - 4 * ε ^ 2)
  have hd_lt : d < 1 / 2 := hd.2.trans hε.2
  have hd_pos : 0 < 1 - 4 * d ^ 2 := by nlinarith [hd.1, hd_lt]
  have hε_pos : 0 < 1 - 4 * ε ^ 2 := by nlinarith [hε.1, hε.2]
  have hcmp : 1 - 4 * ε ^ 2 ≤ 1 - 4 * d ^ 2 := by nlinarith [hd.1, hd.2]
  rw [hEq]
  exact div_le_div_of_nonneg_left (by positivity) hε_pos hcmp

/-- Strict positivity of `(klDiv (tightBernoulli ε) tightBernoulliRef).toReal` on `(0, 1 / 2)`. -/
theorem toReal_klDiv_tightBernoulli_pos {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < (klDiv (tightBernoulli ε) tightBernoulliRef).toReal :=
  lt_of_lt_of_le (by positivity [hε.1]) (two_mul_sq_le_toReal_klDiv_tightBernoulli hε)

/-- Small-perturbation limit `(klDiv (tightBernoulli ε) tightBernoulliRef).toReal / ε^2 → 2`
as `ε → 0⁺`. -/
theorem tendsto_toReal_klDiv_tightBernoulli_div_sq :
    Tendsto
      (fun ε : ℝ ↦ (klDiv (tightBernoulli ε) tightBernoulliRef).toReal / ε ^ 2)
      (𝓝[>] 0) (𝓝 2) := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  have hlo : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) (𝓝[>] 0) (𝓝 2) := tendsto_const_nhds
  have hhi : Tendsto (fun ε : ℝ ↦ 2 / (1 - 4 * ε ^ 2)) (𝓝[>] 0) (𝓝 2) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ 2 / (1 - 4 * ε ^ 2)) 0 :=
      (continuousAt_const.div
        (continuousAt_const.sub (continuousAt_const.mul (continuous_pow 2).continuousAt))
        (by norm_num))
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hmem] with ε hε
    exact (le_div_iff₀ (sq_pos_of_pos hε.1)).2 (two_mul_sq_le_toReal_klDiv_tightBernoulli hε)
  · filter_upwards [hmem] with ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
    rw [div_le_iff₀ hε2]
    refine (toReal_klDiv_tightBernoulli_le_div hε).trans_eq ?_
    ring

/-- Tightness of Pinsker's inequality: `tvDist^2 / klDiv → 2` as `ε → 0⁺` for the symmetric
Bernoulli family. -/
theorem tendsto_tvDist_sq_div_klDiv_tightBernoulli :
    Tendsto
      (fun ε : ℝ ↦
        tvDist (tightBernoulli ε) tightBernoulliRef ^ 2 /
          (klDiv (tightBernoulli ε) tightBernoulliRef).toReal)
      (𝓝[>] 0) (𝓝 2) := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  have hlo : Tendsto (fun ε : ℝ ↦ 2 * (1 - 4 * ε ^ 2)) (𝓝[>] 0) (𝓝 2) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ 2 * (1 - 4 * ε ^ 2)) 0 :=
      continuousAt_const.mul
        (continuousAt_const.sub (continuousAt_const.mul (continuous_pow 2).continuousAt))
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hhi : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) (𝓝[>] 0) (𝓝 2) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hmem] with ε hε
    rw [tvDist_tightBernoulli ⟨hε.1.le, hε.2.le⟩]
    have hkl_pos : 0 < (klDiv (tightBernoulli ε) tightBernoulliRef).toReal :=
      toReal_klDiv_tightBernoulli_pos hε
    have hkl_le := toReal_klDiv_tightBernoulli_le_div hε
    have h14 : 0 < 1 - 4 * ε ^ 2 := by nlinarith [hε.1, hε.2]
    rw [le_div_iff₀ hkl_pos]
    have hmul := mul_le_mul_of_nonneg_left hkl_le (by positivity : 0 ≤ 2 * (1 - 4 * ε ^ 2))
    refine hmul.trans_eq ?_
    field_simp [h14.ne']
  · filter_upwards [hmem] with ε hε
    rw [tvDist_tightBernoulli ⟨hε.1.le, hε.2.le⟩]
    have hkl_pos : 0 < (klDiv (tightBernoulli ε) tightBernoulliRef).toReal :=
      toReal_klDiv_tightBernoulli_pos hε
    rw [div_le_iff₀ hkl_pos]
    linarith [two_mul_sq_le_toReal_klDiv_tightBernoulli hε]

end BinaryWitness

/-! ### 2. Product-space algebraic identities and `n`-step tightness limit -/

section ProductWitness

/-- Product measure `ρ^{⊗ n}` on `Fin n → Bool`. -/
def tightProductMeasure (n : ℕ) (ρ : Measure Bool) :
    Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ ρ

/-- Definitional unfolding of `tightProductMeasure`. -/
theorem tightProductMeasure_def (n : ℕ) (ρ : Measure Bool) :
    tightProductMeasure n ρ = Measure.pi fun _ : Fin n ↦ ρ := by
  rfl

/-- Probability-measure instance for the `n`-fold product `tightProductMeasure n ρ`. -/
instance instIsProbabilityMeasureTightProductMeasure (n : ℕ) (ρ : Measure Bool)
    [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (tightProductMeasure n ρ) := by
  rw [tightProductMeasure_def]
  infer_instance

/-- Tensorization of relative entropy for `tightProductMeasure`:
`klDiv (ρ₁^{⊗ n}) (ρ₂^{⊗ n}) = n * klDiv ρ₁ ρ₂`. -/
theorem klDiv_tightProductMeasure (n : ℕ) (ρ₁ ρ₂ : Measure Bool)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    klDiv (tightProductMeasure n ρ₁) (tightProductMeasure n ρ₂) =
      (n : ℝ≥0∞) * klDiv ρ₁ ρ₂ := by
  rw [tightProductMeasure_def, tightProductMeasure_def, klDiv_pi_eq_multiInfo_add_sum,
    multiInfo_pi, zero_add]
  simp_rw [(measurePreserving_eval (fun _ : Fin n ↦ ρ₁) _).map_eq]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Finiteness of `klDiv (tightProductMeasure n ρ₁) (tightProductMeasure n ρ₂)` when
`klDiv ρ₁ ρ₂ ≠ ⊤`. -/
theorem klDiv_tightProductMeasure_ne_top (n : ℕ) {ρ₁ ρ₂ : Measure Bool}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] (hfin : klDiv ρ₁ ρ₂ ≠ ⊤) :
    klDiv (tightProductMeasure n ρ₁) (tightProductMeasure n ρ₂) ≠ ⊤ := by
  rw [klDiv_tightProductMeasure]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin

/-- Real-valued tensorization of relative entropy for `tightProductMeasure`. -/
theorem toReal_klDiv_tightProductMeasure (n : ℕ) (ρ₁ ρ₂ : Measure Bool)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    (klDiv (tightProductMeasure n ρ₁) (tightProductMeasure n ρ₂)).toReal =
      (n : ℝ) * (klDiv ρ₁ ρ₂).toReal := by
  rw [klDiv_tightProductMeasure, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Extended relative entropy of `tightProductMeasure n (tightBernoulli ε)` relative to
`tightProductMeasure n tightBernoulliRef` for `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem klDiv_tightProductMeasure_tightBernoulli {n : ℕ} {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    klDiv (tightProductMeasure n (tightBernoulli ε))
        (tightProductMeasure n tightBernoulliRef) =
      (n : ℝ≥0∞) * klDiv (tightBernoulli ε) tightBernoulliRef := by
  have : IsProbabilityMeasure (tightBernoulli ε) :=
    isProbabilityMeasure_tightBernoulli hε0 hε1
  exact klDiv_tightProductMeasure n (tightBernoulli ε) tightBernoulliRef

/-- Real relative entropy of `tightProductMeasure n (tightBernoulli ε)` relative to
`tightProductMeasure n tightBernoulliRef` for `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem toReal_klDiv_tightProductMeasure_tightBernoulli {n : ℕ} {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (klDiv (tightProductMeasure n (tightBernoulli ε))
        (tightProductMeasure n tightBernoulliRef)).toReal =
      (n : ℝ) * (klDiv (tightBernoulli ε) tightBernoulliRef).toReal := by
  have : IsProbabilityMeasure (tightBernoulli ε) :=
    isProbabilityMeasure_tightBernoulli hε0 hε1
  exact toReal_klDiv_tightProductMeasure n (tightBernoulli ε) tightBernoulliRef

/-- For any two probability measures `μ` and `ν`, the real total mass of `μ ⊓ ν` equals
`1 - tvDist μ ν / 2`. -/
theorem inf_real_univ_eq_one_sub_half_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ ⊓ ν).real univ = 1 - tvDist μ ν / 2 := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hmod := congrArg (fun m : Measure α ↦ m univ) (Measure.inf_add_sup μ ν)
  simp only [add_apply, measure_univ] at hmod
  have hsup_ne : (μ ⊔ ν) univ ≠ ⊤ := by
    have hle : (μ ⊔ ν) univ ≤ (μ ⊓ ν) univ + (μ ⊔ ν) univ := le_add_self
    rw [hmod] at hle
    exact (hle.trans_lt (by norm_num)).ne
  have hmodR := congrArg ENNReal.toReal hmod
  rw [ENNReal.toReal_add (measure_ne_top (μ ⊓ ν) univ) hsup_ne] at hmodR
  have h2 : (1 + 1 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at hmodR
  have htv := Measure.tvDist_eq_sup_real_univ_sub_inf_real_univ μ ν
  simp only [measureReal_def] at htv ⊢
  linarith

/-- For any two probability measures `μ` and `ν`, the extended total mass of `μ ⊓ ν` equals
`ENNReal.ofReal (1 - tvDist μ ν / 2)`. -/
theorem inf_univ_eq_ofReal_one_sub_half_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ ⊓ ν) univ = ENNReal.ofReal (1 - tvDist μ ν / 2) := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  rw [← inf_real_univ_eq_one_sub_half_tvDist μ ν, ofReal_measureReal (measure_ne_top (μ ⊓ ν) univ)]

/-- Real meet mass `((tightBernoulli ε) ⊓ tightBernoulliRef).real univ = 1 - ε` for
`ε ∈ [0, 1 / 2]`. -/
theorem tightBernoulli_inf_tightBernoulliRef_real_univ {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    ((tightBernoulli ε) ⊓ tightBernoulliRef).real univ = 1 - ε := by
  have : IsProbabilityMeasure (tightBernoulli ε) :=
    isProbabilityMeasure_tightBernoulli_of_mem_Icc hε
  rw [inf_real_univ_eq_one_sub_half_tvDist, tvDist_tightBernoulli hε]
  ring

/-- Meet mass `|(tightBernoulli ε) ⊓ tightBernoulliRef| = ENNReal.ofReal (1 - ε)` for
`ε ∈ [0, 1 / 2]`. -/
theorem tightBernoulli_inf_tightBernoulliRef_univ {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    ((tightBernoulli ε) ⊓ tightBernoulliRef) univ = ENNReal.ofReal (1 - ε) := by
  have : IsProbabilityMeasure (tightBernoulli ε) :=
    isProbabilityMeasure_tightBernoulli_of_mem_Icc hε
  rw [inf_univ_eq_ofReal_one_sub_half_tvDist, tvDist_tightBernoulli hε]
  ring_nf

/-- Real geometric-sum identity for the iterated TV expansion:
`∑ k : Fin n, 2 * ε * (1 - ε)^k = 2 - 2 * (1 - ε)^n`. -/
theorem tightIteratedTVSum_eq (n : ℕ) (ε : ℝ) :
    (∑ k : Fin n, 2 * ε * (1 - ε) ^ (k : ℕ)) = 2 - 2 * (1 - ε) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 * ε * (1 - ε) ^ k), ← Finset.mul_sum]
  have hgeom := geom_sum_mul_neg (1 - ε) n
  have h1 : 1 - (1 - ε) = ε := by ring
  rw [h1] at hgeom
  calc
    2 * ε * ∑ x ∈ Finset.range n, (1 - ε) ^ x =
        2 * ((∑ x ∈ Finset.range n, (1 - ε) ^ x) * ε) := by ring
    _ = 2 * (1 - (1 - ε) ^ n) := by rw [hgeom]
    _ = 2 - 2 * (1 - ε) ^ n := by ring

/-- Extended-nonnegative geometric-sum identity for the iterated TV expansion of
`tightBernoulli ε` and `tightBernoulliRef` when `ε ∈ [0, 1 / 2]`. -/
theorem tightIteratedETVSum_eq (n : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    (∑ k : Fin n,
        etvDist (tightBernoulli ε) tightBernoulliRef *
          (((tightBernoulli ε) ⊓ tightBernoulliRef) univ) ^ (k : ℕ)) =
      ENNReal.ofReal (2 - 2 * (1 - ε) ^ n) := by
  rw [etvDist_tightBernoulli hε, tightBernoulli_inf_tightBernoulliRef_univ hε]
  have h1ε : 0 ≤ 1 - ε := by linarith [hε.2]
  have h2ε : 0 ≤ 2 * ε := by linarith [hε.1]
  have hterm (k : Fin n) :
      ENNReal.ofReal (2 * ε) * (ENNReal.ofReal (1 - ε)) ^ (k : ℕ) =
        ENNReal.ofReal (2 * ε * (1 - ε) ^ (k : ℕ)) := by
    rw [← ENNReal.ofReal_pow h1ε, ← ENNReal.ofReal_mul h2ε]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg h2ε (pow_nonneg h1ε _)),
    tightIteratedTVSum_eq n ε]

/-- First-order derivative limit `(2 - 2 * (1 - ε)^n) / ε → 2 * n` as `ε → 0⁺`. -/
theorem tendsto_tightIteratedTV_div_self (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ (2 - 2 * (1 - ε) ^ n) / ε) (𝓝[>] 0) (𝓝 (2 * (n : ℝ))) := by
  have hsub : HasDerivAt (fun ε : ℝ ↦ 1 - ε) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hpow : HasDerivAt (fun ε : ℝ ↦ (1 - ε) ^ n) (-(n : ℝ)) 0 := by
    have hp := hsub.pow n
    simp only [sub_zero, one_pow, mul_one, mul_neg] at hp
    exact hp
  have hf : HasDerivAt (fun ε : ℝ ↦ 2 - 2 * (1 - ε) ^ n) (2 * (n : ℝ)) 0 :=
    ((hpow.const_mul 2).const_sub 2).congr_deriv (by ring)
  have hslope := hf.tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).ne')
  refine hslope.congr' (Eventually.of_forall fun ε ↦ ?_)
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Asymptotic tightness ratio for the `n`-period Bernoulli witness (`1 ≤ n`):
`(2 - 2 * (1 - ε)^n)^2 / (n^2 * (klDiv (tightBernoulli ε) tightBernoulliRef).toReal) → 2`
as `ε → 0⁺`. -/
theorem tendsto_tightProduct_ratio {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun ε : ℝ ↦
        (2 - 2 * (1 - ε) ^ n) ^ 2 /
          ((n : ℝ) * ((n : ℝ) * (klDiv (tightBernoulli ε) tightBernoulliRef).toReal)))
      (𝓝[>] 0) (𝓝 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnum :
      Tendsto (fun ε : ℝ ↦ ((2 - 2 * (1 - ε) ^ n) / ε) ^ 2)
        (𝓝[>] 0) (𝓝 ((2 * (n : ℝ)) ^ 2)) :=
    (tendsto_tightIteratedTV_div_self n).pow 2
  have hden :
      Tendsto
        (fun ε : ℝ ↦
          (n : ℝ) ^ 2 * ((klDiv (tightBernoulli ε) tightBernoulliRef).toReal / ε ^ 2))
        (𝓝[>] 0) (𝓝 ((n : ℝ) ^ 2 * 2)) :=
    tendsto_const_nhds.mul tendsto_toReal_klDiv_tightBernoulli_div_sq
  have hden_ne : (n : ℝ) ^ 2 * 2 ≠ 0 := by positivity
  have hlim : (2 * (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * 2) = 2 := by
    field_simp [hn0]
  rw [← hlim]
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := (mem_Ioi.mp hε).ne'
  dsimp only [Pi.div_apply]
  field_simp [hε0, hn0]

/-- Asymptotic tightness ratio written directly with the product-measure relative entropy
`klDiv (tightProductMeasure n (tightBernoulli ε)) (tightProductMeasure n tightBernoulliRef)`. -/
theorem tendsto_tightProduct_ratio_productKL {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun ε : ℝ ↦
        (2 - 2 * (1 - ε) ^ n) ^ 2 /
          ((n : ℝ) *
            (klDiv (tightProductMeasure n (tightBernoulli ε))
              (tightProductMeasure n tightBernoulliRef)).toReal))
      (𝓝[>] 0) (𝓝 2) := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  refine (tendsto_tightProduct_ratio hn).congr' ?_
  filter_upwards [hmem] with ε hε
  rw [toReal_klDiv_tightProductMeasure_tightBernoulli (by linarith [hε.1]) hε.2.le]

end ProductWitness

/-! ### 3. General-space witness with half-measure events -/

section GeneralHalfEventWitness

/-- Perturbation of a probability measure `ν₀` along a measurable half-measure event `A₀`
(`ν₀ A₀ = 2⁻¹`), scaling `A₀` by `1 + 2 * ε` and `A₀ᶜ` by `1 - 2 * ε`. -/
def tightHalfEventMeasure {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) (A₀ : Set α) (ε : ℝ) : Measure α :=
  ENNReal.ofReal (1 + 2 * ε) • ν₀.restrict A₀ +
    ENNReal.ofReal (1 - 2 * ε) • ν₀.restrict A₀ᶜ

/-- Definitional unfolding of `tightHalfEventMeasure`. -/
theorem tightHalfEventMeasure_def {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) (A₀ : Set α) (ε : ℝ) :
    tightHalfEventMeasure ν₀ A₀ ε =
      ENNReal.ofReal (1 + 2 * ε) • ν₀.restrict A₀ +
        ENNReal.ofReal (1 - 2 * ε) • ν₀.restrict A₀ᶜ := by
  rfl

/-- On `Bool`, perturbing `tightBernoulliRef` along `{false}` recovers `tightBernoulli ε`. -/
theorem tightHalfEventMeasure_tightBernoulliRef_singleton_false (ε : ℝ) :
    tightHalfEventMeasure tightBernoulliRef {false} ε = tightBernoulli ε := by
  have hmul : ∀ a : ℝ, ENNReal.ofReal a * 2⁻¹ = ENNReal.ofReal (a / 2) := by
    intro a
    by_cases ha : 0 ≤ a
    · rw [inv_two_eq_ofReal, ← ENNReal.ofReal_mul ha]
      congr 1
      ring
    · have ha' : a ≤ 0 := le_of_not_ge ha
      rw [ENNReal.ofReal_of_nonpos ha', zero_mul, ENNReal.ofReal_of_nonpos (by linarith)]
  refine Measure.ext_iff_singleton.2 fun b ↦ ?_
  cases b
  · have hinter : ({false} : Set Bool) ∩ ({false} : Set Bool)ᶜ = ∅ := Set.inter_compl_self _
    rw [tightHalfEventMeasure_def, tightBernoulli_false, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton false),
      Measure.restrict_apply (measurableSet_singleton false), Set.inter_self, hinter,
      measure_empty, mul_zero, add_zero, tightBernoulliRef_singleton, hmul (1 + 2 * ε)]
    congr 2
    ring
  · have hinter : ({true} : Set Bool) ∩ {false} = ∅ := by simp
    have hinterc : ({true} : Set Bool) ∩ ({false} : Set Bool)ᶜ = {true} := by simp
    rw [tightHalfEventMeasure_def, tightBernoulli_true, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton true),
      Measure.restrict_apply (measurableSet_singleton true), hinter, hinterc,
      measure_empty, mul_zero, zero_add, tightBernoulliRef_singleton, hmul (1 - 2 * ε)]
    congr 2
    ring

/-- `tightHalfEventMeasure ν₀ A₀ ε` is given by the two-piece indicator density
`A₀.indicator (fun _ ↦ ofReal (1 + 2 * ε)) + A₀ᶜ.indicator (fun _ ↦ ofReal (1 - 2 * ε))`
with respect to `ν₀`. -/
theorem tightHalfEventMeasure_eq_withDensity {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) {A₀ : Set α} (hAm : MeasurableSet A₀) (ε : ℝ) :
    tightHalfEventMeasure ν₀ A₀ ε =
      ν₀.withDensity
        (A₀.indicator (fun _ ↦ ENNReal.ofReal (1 + 2 * ε)) +
          A₀ᶜ.indicator (fun _ ↦ ENNReal.ofReal (1 - 2 * ε))) := by
  rw [withDensity_add_left (measurable_const.indicator hAm), withDensity_indicator hAm,
    withDensity_indicator hAm.compl, withDensity_const, withDensity_const,
    tightHalfEventMeasure_def]

/-- Absolute continuity `tightHalfEventMeasure ν₀ A₀ ε ≪ ν₀` for any measurable set `A₀`. -/
theorem tightHalfEventMeasure_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) {A₀ : Set α} (hAm : MeasurableSet A₀) (ε : ℝ) :
    tightHalfEventMeasure ν₀ A₀ ε ≪ ν₀ := by
  rw [tightHalfEventMeasure_eq_withDensity ν₀ hAm ε]
  exact withDensity_absolutelyContinuous ν₀ _

private lemma measure_compl_eq_inv_two {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A₀ : Set α}
    (hAm : MeasurableSet A₀) (hA : ν₀ A₀ = 2⁻¹) :
    ν₀ A₀ᶜ = 2⁻¹ := by
  rw [measure_compl hAm (measure_ne_top ν₀ A₀), measure_univ, hA]
  have h1 : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
  rw [h1, ENNReal.add_sub_cancel_right (by simp)]

/-- Total mass of `tightHalfEventMeasure ν₀ A₀ ε` equals `1` when `ν₀ A₀ = 2⁻¹` and
`-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem tightHalfEventMeasure_univ {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A₀ : Set α}
    (hAm : MeasurableSet A₀) (hA : ν₀ A₀ = 2⁻¹) {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    tightHalfEventMeasure ν₀ A₀ ε univ = 1 := by
  rw [tightHalfEventMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    hA, measure_compl_eq_inv_two ν₀ hAm hA, inv_two_eq_ofReal,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show (1 + 2 * ε) * (1 / 2) + (1 - 2 * ε) * (1 / 2) = 1 by ring, ENNReal.ofReal_one]

/-- When `ν₀ A₀ = 2⁻¹` and `-1 / 2 ≤ ε ≤ 1 / 2`, `tightHalfEventMeasure ν₀ A₀ ε` is a
probability measure. -/
theorem isProbabilityMeasure_tightHalfEventMeasure {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A₀ : Set α}
    (hAm : MeasurableSet A₀) (hA : ν₀ A₀ = 2⁻¹) {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    IsProbabilityMeasure (tightHalfEventMeasure ν₀ A₀ ε) :=
  ⟨tightHalfEventMeasure_univ ν₀ hAm hA hε0 hε1⟩

/-- Extended total variation distance `etvDist (tightHalfEventMeasure ν₀ A₀ ε) ν₀ = ofReal (2ε)`
for `ε ∈ [0, 1 / 2]`. -/
theorem etvDist_tightHalfEventMeasure {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A₀ : Set α}
    (hAm : MeasurableSet A₀) (hA : ν₀ A₀ = 2⁻¹) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    etvDist (tightHalfEventMeasure ν₀ A₀ ε) ν₀ = ENNReal.ofReal (2 * ε) := by
  let μ := tightHalfEventMeasure ν₀ A₀ ε
  have hμA : μ.restrict A₀ = ENNReal.ofReal (1 + 2 * ε) • ν₀.restrict A₀ := by
    rw [show μ = tightHalfEventMeasure ν₀ A₀ ε from rfl, tightHalfEventMeasure_def,
      Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict hAm, inter_self,
      Measure.restrict_restrict hAm, inter_compl_self, Measure.restrict_empty,
      smul_zero, add_zero]
  have hμAc : μ.restrict A₀ᶜ = ENNReal.ofReal (1 - 2 * ε) • ν₀.restrict A₀ᶜ := by
    rw [show μ = tightHalfEventMeasure ν₀ A₀ ε from rfl, tightHalfEventMeasure_def,
      Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict hAm.compl, compl_inter_self, Measure.restrict_empty,
      Measure.restrict_restrict hAm.compl, inter_self, smul_zero, zero_add]
  have hgeA : ν₀.restrict A₀ ≤ μ.restrict A₀ := by
    rw [hμA]
    refine Measure.le_iff.2 fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + 2 * ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [hε.1])
    exact le_mul_of_one_le_left bot_le hc
  have hleAc : μ.restrict A₀ᶜ ≤ ν₀.restrict A₀ᶜ := by
    rw [hμAc]
    refine Measure.le_iff.2 fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    have hc : ENNReal.ofReal (1 - 2 * ε) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [hε.1])
    exact mul_le_of_le_one_left bot_le hc
  have hμAc_fin : IsFiniteMeasure (μ.restrict A₀ᶜ) := isFiniteMeasure_of_le _ hleAc
  have hpart1 : etvDist (μ.restrict A₀) (ν₀.restrict A₀) = ENNReal.ofReal ε := by
    rw [etvDist_of_ge hgeA, hμA, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, hA, inv_two_eq_ofReal,
      ← ENNReal.ofReal_mul (by linarith [hε.1]), ← ENNReal.ofReal_sub _ (by norm_num)]
    congr 1
    ring
  have hpart2 : etvDist (μ.restrict A₀ᶜ) (ν₀.restrict A₀ᶜ) = ENNReal.ofReal ε := by
    rw [etvDist_of_le hleAc, hμAc, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, measure_compl_eq_inv_two ν₀ hAm hA, inv_two_eq_ofReal,
      ← ENNReal.ofReal_mul (by linarith [hε.2]), ← ENNReal.ofReal_sub _ (by linarith [hε.2])]
    congr 1
    ring
  rw [← etvDist_restrict_add_compl hAm, hpart1, hpart2, ← ENNReal.ofReal_add hε.1 hε.1]
  congr 1
  ring

/-- Real total variation distance `tvDist (tightHalfEventMeasure ν₀ A₀ ε) ν₀ = 2 * ε` for
`ε ∈ [0, 1 / 2]`. -/
theorem tvDist_tightHalfEventMeasure {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A₀ : Set α}
    (hAm : MeasurableSet A₀) (hA : ν₀ A₀ = 2⁻¹) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    tvDist (tightHalfEventMeasure ν₀ A₀ ε) ν₀ = 2 * ε := by
  rw [tvDist, etvDist_tightHalfEventMeasure ν₀ hAm hA hε,
    ENNReal.toReal_ofReal (by linarith [hε.1])]

/-- Meet mass `|tightHalfEventMeasure ν₀ A₀ ε ⊓ ν₀| = ENNReal.ofReal (1 - ε)` for
`ε ∈ [0, 1 / 2]`. -/
theorem tightHalfEventMeasure_inf_univ {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A₀ : Set α}
    (hAm : MeasurableSet A₀) (hA : ν₀ A₀ = 2⁻¹) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    ((tightHalfEventMeasure ν₀ A₀ ε) ⊓ ν₀) univ = ENNReal.ofReal (1 - ε) := by
  have : IsProbabilityMeasure (tightHalfEventMeasure ν₀ A₀ ε) :=
    isProbabilityMeasure_tightHalfEventMeasure ν₀ hAm hA (by linarith [hε.1]) hε.2
  rw [inf_univ_eq_ofReal_one_sub_half_tvDist, tvDist_tightHalfEventMeasure ν₀ hAm hA hε]
  ring_nf

/-- Real meet mass `(tightHalfEventMeasure ν₀ A₀ ε ⊓ ν₀).real univ = 1 - ε` for
`ε ∈ [0, 1 / 2]`. -/
theorem tightHalfEventMeasure_inf_real_univ {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A₀ : Set α}
    (hAm : MeasurableSet A₀) (hA : ν₀ A₀ = 2⁻¹) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    ((tightHalfEventMeasure ν₀ A₀ ε) ⊓ ν₀).real univ = 1 - ε := by
  have : IsProbabilityMeasure (tightHalfEventMeasure ν₀ A₀ ε) :=
    isProbabilityMeasure_tightHalfEventMeasure ν₀ hAm hA (by linarith [hε.1]) hε.2
  rw [inf_real_univ_eq_one_sub_half_tvDist, tvDist_tightHalfEventMeasure ν₀ hAm hA hε]
  ring

/-- Relative entropy invariance: `klDiv (tightHalfEventMeasure ν₀ A₀ ε) ν₀` matches
`klDiv (tightBernoulli ε) tightBernoulliRef` whenever `ν₀ A₀ = 2⁻¹` and `-1 / 2 ≤ ε ≤ 1 / 2`. -/
theorem klDiv_tightHalfEventMeasure {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A₀ : Set α}
    (hAm : MeasurableSet A₀) (hA : ν₀ A₀ = 2⁻¹) {ε : ℝ}
    (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    klDiv (tightHalfEventMeasure ν₀ A₀ ε) ν₀ =
      klDiv (tightBernoulli ε) tightBernoulliRef := by
  have : IsProbabilityMeasure (tightHalfEventMeasure ν₀ A₀ ε) :=
    isProbabilityMeasure_tightHalfEventMeasure ν₀ hAm hA hε0 hε1
  let w : α → ℝ≥0∞ :=
    A₀.indicator (fun _ ↦ ENNReal.ofReal (1 + 2 * ε)) +
      A₀ᶜ.indicator (fun _ ↦ ENNReal.ofReal (1 - 2 * ε))
  have hw_meas : Measurable w :=
    (measurable_const.indicator hAm).add (measurable_const.indicator hAm.compl)
  have hμ_eq : tightHalfEventMeasure ν₀ A₀ ε = ν₀.withDensity w :=
    tightHalfEventMeasure_eq_withDensity ν₀ hAm ε
  have hac : tightHalfEventMeasure ν₀ A₀ ε ≪ ν₀ :=
    tightHalfEventMeasure_absolutelyContinuous ν₀ hAm ε
  have hrn : (tightHalfEventMeasure ν₀ A₀ ε).rnDeriv ν₀ =ᵐ[ν₀] w := by
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity ν₀ hw_meas
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hcongr :
      ∫⁻ x, ENNReal.ofReal (klFun ((tightHalfEventMeasure ν₀ A₀ ε).rnDeriv ν₀ x).toReal) ∂ν₀ =
        ∫⁻ x, ENNReal.ofReal (klFun (w x).toReal) ∂ν₀ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn] with x hx
    rw [hx]
  rw [hcongr, ← lintegral_add_compl _ hAm]
  have hA1 :
      ∫⁻ x in A₀, ENNReal.ofReal (klFun (w x).toReal) ∂ν₀ =
        ENNReal.ofReal (klFun (1 + 2 * ε)) * 2⁻¹ := by
    have hfun : EqOn (fun x ↦ ENNReal.ofReal (klFun (w x).toReal))
        (fun _ ↦ ENNReal.ofReal (klFun (1 + 2 * ε))) A₀ := fun x hx ↦ by
      have hnot : x ∉ A₀ᶜ := Set.notMem_compl_iff.mpr hx
      dsimp only [w]
      rw [Pi.add_apply, Set.indicator_of_mem hx, Set.indicator_of_notMem hnot, add_zero,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + 2 * ε)]
    rw [setLIntegral_congr_fun hAm hfun, setLIntegral_const, hA]
  have hA2 :
      ∫⁻ x in A₀ᶜ, ENNReal.ofReal (klFun (w x).toReal) ∂ν₀ =
        ENNReal.ofReal (klFun (1 - 2 * ε)) * 2⁻¹ := by
    have hfun : EqOn (fun x ↦ ENNReal.ofReal (klFun (w x).toReal))
        (fun _ ↦ ENNReal.ofReal (klFun (1 - 2 * ε))) A₀ᶜ := fun x hx ↦ by
      have hnot : x ∉ A₀ := hx
      dsimp only [w]
      rw [Pi.add_apply, Set.indicator_of_notMem hnot, Set.indicator_of_mem hx, zero_add,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - 2 * ε)]
    rw [setLIntegral_congr_fun hAm.compl hfun, setLIntegral_const,
      measure_compl_eq_inv_two ν₀ hAm hA]
  have hk1 : 0 ≤ klFun (1 + 2 * ε) := klFun_nonneg (by linarith)
  have hk2 : 0 ≤ klFun (1 - 2 * ε) := klFun_nonneg (by linarith)
  rw [hA1, hA2, inv_two_eq_ofReal, ← ENNReal.ofReal_mul hk1, ← ENNReal.ofReal_mul hk2,
    ← ENNReal.ofReal_add (mul_nonneg hk1 (by norm_num)) (mul_nonneg hk2 (by norm_num)),
    klDiv_tightBernoulli hε0 hε1]
  congr 1
  simp only [klFun_apply]
  ring

/-- Product relative entropy for general spaces where each coordinate factor `ν i` admits a
measurable event `A i` of measure `1 / 2`. -/
theorem klDiv_pi_tightHalfEventMeasure {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] (A : ∀ i, Set (X i))
    (hAm : ∀ i, MeasurableSet (A i)) (hA : ∀ i, ν i (A i) = 2⁻¹)
    {ε : ℝ} (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    klDiv (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε) (Measure.pi ν) =
      (n : ℝ≥0∞) * klDiv (tightBernoulli ε) tightBernoulliRef := by
  have _ (i : Fin n) : IsProbabilityMeasure (tightHalfEventMeasure (ν i) (A i) ε) :=
    isProbabilityMeasure_tightHalfEventMeasure (ν i) (hAm i) (hA i) hε0 hε1
  rw [klDiv_pi_eq_multiInfo_add_sum, multiInfo_pi, zero_add]
  have hcoord (i : Fin n) :
      klDiv ((Measure.pi fun j ↦ tightHalfEventMeasure (ν j) (A j) ε).map (Function.eval i))
          (ν i) =
        klDiv (tightBernoulli ε) tightBernoulliRef := by
    rw [(measurePreserving_eval (fun j ↦ tightHalfEventMeasure (ν j) (A j) ε) i).map_eq,
      klDiv_tightHalfEventMeasure (ν i) (hAm i) (hA i) hε0 hε1]
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Real-valued product relative entropy for general spaces with half-measure events. -/
theorem toReal_klDiv_pi_tightHalfEventMeasure {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] (A : ∀ i, Set (X i))
    (hAm : ∀ i, MeasurableSet (A i)) (hA : ∀ i, ν i (A i) = 2⁻¹)
    {ε : ℝ} (hε0 : -(1 / 2 : ℝ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (klDiv (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε) (Measure.pi ν)).toReal =
      (n : ℝ) * (klDiv (tightBernoulli ε) tightBernoulliRef).toReal := by
  rw [klDiv_pi_tightHalfEventMeasure ν A hAm hA hε0 hε1, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

/-- Asymptotic tightness limit for arbitrary product spaces where every factor `ν i` contains
a measurable set `A i` of measure `1 / 2`. -/
theorem tendsto_tightHalfEvent_ratio {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] (A : ∀ i, Set (X i))
    (hAm : ∀ i, MeasurableSet (A i)) (hA : ∀ i, ν i (A i) = 2⁻¹) :
    Tendsto
      (fun ε : ℝ ↦
        (2 - 2 * (1 - ε) ^ n) ^ 2 /
          ((n : ℝ) *
            (klDiv (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε)
              (Measure.pi ν)).toReal))
      (𝓝[>] 0) (𝓝 2) := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  refine (tendsto_tightProduct_ratio hn).congr' ?_
  filter_upwards [hmem] with ε hε
  rw [toReal_klDiv_pi_tightHalfEventMeasure ν A hAm hA (by linarith [hε.1]) hε.2.le]

end GeneralHalfEventWitness

end Papers.arxiv_2506_22106
