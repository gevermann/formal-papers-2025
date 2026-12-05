module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Lanier, Julien Béguinot, Olivier
   Rioul, "From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum
   $f$-Divergence", arXiv:2501.14340 (v1), https://arxiv.org/abs/2501.14340. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Classical $f$-Divergences, Improved $\chi^2$-Pinsker, and Reverse Pinsker Inequalities

This module formalizes the classical discrete $f$-divergence framework and the classical
inequalities lifted to the quantum setting in Lanier, Béguinot, and Rioul (`arXiv:2501.14340v1`):
Csiszár $f$-divergences on canonical `ProbabilityTheory.IsProbDist`, nonnegativity, the classical
data-processing inequality under stochastic channels, the bridge to the measure-theoretic
`InformationTheory.fDiv` on finite measurable spaces, total variation and Pearson $\chi^2$
divergences, the Nishiyama–Sason improved classical $\chi^2$-Pinsker inequality, Binette's
classical reverse Pinsker inequality, and Binette's ternary equality witness.

## Main declarations

* `Papers.arxiv_2501_14340.classicalFDiv`, `Papers.arxiv_2501_14340.classicalFDiv_def`,
  `Papers.arxiv_2501_14340.classicalFDiv_self`,
  `Papers.arxiv_2501_14340.classicalFDiv_congr`,
  `Papers.arxiv_2501_14340.classicalFDiv_mul_left`,
  `Papers.arxiv_2501_14340.classicalFDiv_nonneg`: classical Csiszár $f$-divergence and
  nonnegativity via Jensen's inequality.
* `Papers.arxiv_2501_14340.applyClassicalChannel`,
  `Papers.arxiv_2501_14340.applyClassicalChannel_def`,
  `Papers.arxiv_2501_14340.isProbDist_applyClassicalChannel`,
  `Papers.arxiv_2501_14340.applyClassicalChannel_eq_zero`,
  `Papers.arxiv_2501_14340.classicalFDiv_channel_le`: classical stochastic channels and the
  classical data-processing inequality.
* `Papers.arxiv_2501_14340.probMeasureOfDist`,
  `Papers.arxiv_2501_14340.probMeasureOfDist_def`,
  `Papers.arxiv_2501_14340.probMeasureOfDist_singleton`,
  `Papers.arxiv_2501_14340.isProbabilityMeasure_probMeasureOfDist`,
  `Papers.arxiv_2501_14340.probMeasureOfDist_absolutelyContinuous`,
  `Papers.arxiv_2501_14340.fDiv_probMeasureOfDist`: bridge from `classicalFDiv` to
  `InformationTheory.fDiv` on finite measurable spaces.
* `Papers.arxiv_2501_14340.classicalTV`, `Papers.arxiv_2501_14340.classicalTV_def`,
  `Papers.arxiv_2501_14340.classicalTV_nonneg`, `Papers.arxiv_2501_14340.classicalTV_self`,
  `Papers.arxiv_2501_14340.classicalTV_comm`,
  `Papers.arxiv_2501_14340.classicalTV_eq_zero_iff`,
  `Papers.arxiv_2501_14340.classicalTV_le_two`,
  `Papers.arxiv_2501_14340.classicalTV_lt_two_of_ac`,
  `Papers.arxiv_2501_14340.classicalFDiv_abs_sub_one`: classical total variation distance and
  its $f$-divergence representation for `f(x) = |x - 1|`.
* `Papers.arxiv_2501_14340.classicalChiSq`, `Papers.arxiv_2501_14340.classicalChiSq_def`,
  `Papers.arxiv_2501_14340.classicalChiSq_nonneg`,
  `Papers.arxiv_2501_14340.classicalChiSq_self`,
  `Papers.arxiv_2501_14340.classicalChiSq_eq_sum_sq_div_sub_one`,
  `Papers.arxiv_2501_14340.classicalFDiv_sq_sub_one`,
  `Papers.arxiv_2501_14340.classicalFDiv_sub_one_sq`: classical Pearson $\chi^2$-divergence and
  its $f$-divergence representations for `f(x) = x ^ 2 - 1` and `f(x) = (x - 1) ^ 2`.
* `Papers.arxiv_2501_14340.classicalTV_sq_le_classicalChiSq`,
  `Papers.arxiv_2501_14340.nishiyama_sason_chiSq`,
  `Papers.arxiv_2501_14340.nishiyama_sason_chiSq_le`,
  `Papers.arxiv_2501_14340.nishiyama_sason_chiSq_ge`: classical $\chi^2$-Pinsker inequality and
  Nishiyama–Sason piecewise improvement.
* `Papers.arxiv_2501_14340.binette_reverse_pinsker`,
  `Papers.arxiv_2501_14340.binette_reverse_pinsker_min_max`,
  `Papers.arxiv_2501_14340.binette_ternary_equality_witness`: Binette's classical reverse
  Pinsker upper bound and ternary sharpness witness.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2501.14340v1`):
* Section I (Definition 1, Eq. (1), Eq. (2)): `ProbabilityTheory.IsProbDist`, `classicalFDiv`,
  `classicalFDiv_nonneg`, `applyClassicalChannel`, `classicalFDiv_channel_le`, and the
  `fDiv_probMeasureOfDist` bridge.
* Section II.B (Eq. (23), `f(x) = x^2 - 1`, `f(x) = (x - 1)^2`, Eq. (26)
  `f(x) = |x - 1|`): `classicalChiSq`, `classicalChiSq_eq_sum_sq_div_sub_one`,
  `classicalFDiv_sq_sub_one`, `classicalFDiv_sub_one_sq`, `classicalTV`,
  `classicalFDiv_abs_sub_one`.
* Section III.A (Eq. (43)):
  `classicalTV_sq_le_classicalChiSq`, `nishiyama_sason_chiSq`, `nishiyama_sason_chiSq_le`,
  `nishiyama_sason_chiSq_ge`.
* Section III.B (Eq. (48), ternary sharpness witness):
  `binette_reverse_pinsker`, `binette_reverse_pinsker_min_max`,
  `binette_ternary_equality_witness`.
-/

public section

namespace Papers.arxiv_2501_14340

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

/-! ### Classical $f$-divergence on `ProbabilityTheory.IsProbDist` -/

section ClassicalFDiv

/-- Classical Csiszár $f$-divergence `D_f(p ‖ q) = ∑ i, f (p i / q i) * q i` between discrete
weight functions `p, q : ι → ℝ`. -/
noncomputable def classicalFDiv (f : ℝ → ℝ) {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, f (p i / q i) * q i

/-- Definitional unfolding of `classicalFDiv`. -/
theorem classicalFDiv_def (f : ℝ → ℝ) {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    classicalFDiv f p q = ∑ i, f (p i / q i) * q i := by rfl

/-- Classical $f$-divergence from any weight function `p` to itself vanishes when `f 1 = 0`. -/
@[simp, grind =]
theorem classicalFDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    classicalFDiv f p p = 0 := by
  rw [classicalFDiv_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hp : p i = 0
  · simp [hp]
  · simp [div_self hp, hf1]

/-- Pointwise agreement of generators on `[0, ∞)` preserves `classicalFDiv` for entrywise
nonnegative weight functions. -/
theorem classicalFDiv_congr {f g : ℝ → ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hfg : ∀ x ≥ 0, f x = g x) :
    classicalFDiv f p q = classicalFDiv g p q := by
  rw [classicalFDiv_def, classicalFDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfg (p i / q i) (div_nonneg (hp i) (hq i))]

/-- When `q` is nowhere zero and `p i = c i * q i`, `classicalFDiv f p q` simplifies to
`∑ i, f (c i) * q i`. -/
theorem classicalFDiv_mul_left {f : ℝ → ℝ} {ι : Type*} [Fintype ι] {c q : ι → ℝ}
    (hq : ∀ i, q i ≠ 0) :
    classicalFDiv f (fun i ↦ c i * q i) q = ∑ i, f (c i) * q i := by
  rw [classicalFDiv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_cancel_right₀ _ (hq i)]

/-- **Nonnegativity of classical $f$-divergence**: for a convex generator `f` on `[0, ∞)` with
`f 1 = 0` and probability distributions `p, q` with `q i = 0 → p i = 0`, `0 ≤ D_f(p ‖ q)`. -/
theorem classicalFDiv_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpq : ∀ i, q i = 0 → p i = 0) :
    0 ≤ classicalFDiv f p q := by
  have hjensen := hf.map_sum_le (t := Finset.univ) (w := q) (p := fun i ↦ p i / q i)
    (fun i _ ↦ hq.1 i) hq.2 (fun i _ ↦ div_nonneg (hp.1 i) (hq.1 i))
  have hmean : (∑ i, q i • (p i / q i)) = 1 := by
    calc (∑ i, q i • (p i / q i))
        = ∑ i, p i := Finset.sum_congr rfl fun i _ ↦ by
          simp only [smul_eq_mul]
          by_cases hqi : q i = 0
          · simp [hqi, hpq i hqi]
          · exact mul_div_cancel₀ _ hqi
      _ = 1 := hp.2
  rw [hmean, hf1] at hjensen
  refine hjensen.trans_eq ?_
  rw [classicalFDiv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_comm]

/-- Action of a classical stochastic channel `W : κ → ι → ℝ` on a weight vector `p : ι → ℝ`. -/
def applyClassicalChannel {ι κ : Type*} [Fintype ι] (W : κ → ι → ℝ) (p : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, W j i * p i

/-- Definitional unfolding of `applyClassicalChannel`. -/
theorem applyClassicalChannel_def {ι κ : Type*} [Fintype ι] (W : κ → ι → ℝ) (p : ι → ℝ)
    (j : κ) :
    applyClassicalChannel W p j = ∑ i, W j i * p i := by rfl

/-- A classical stochastic channel maps probability distributions to probability
distributions. -/
theorem isProbDist_applyClassicalChannel {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : κ → ι → ℝ} (hW_nn : ∀ i j, 0 ≤ W j i) (hW_sum : ∀ i, ∑ j, W j i = 1)
    {p : ι → ℝ} (hp : IsProbDist p) :
    IsProbDist (applyClassicalChannel W p) := by
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW_nn i j) (hp.1 i), ?_⟩
  simp_rw [applyClassicalChannel_def]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ j, W j i * p i
      = ∑ i, (∑ j, W j i) * p i := Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm
    _ = ∑ i, p i := Finset.sum_congr rfl fun i _ ↦ by rw [hW_sum i, one_mul]
    _ = 1 := hp.2

/-- A classical stochastic channel preserves absolute continuity (`q i = 0 → p i = 0`). -/
theorem applyClassicalChannel_eq_zero {ι κ : Type*} [Fintype ι]
    {W : κ → ι → ℝ} (hW_nn : ∀ i j, 0 ≤ W j i)
    {p q : ι → ℝ} (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0)
    (j : κ) (h : applyClassicalChannel W q j = 0) :
    applyClassicalChannel W p j = 0 := by
  rw [applyClassicalChannel_def] at h ⊢
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hW_nn i j) (hq.1 i))).mp h
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with hW0 | hq0
  · simp [hW0]
  · simp [hpq i hq0]

/-- **Classical data-processing inequality**: for any convex generator `f` on `[0, ∞)` and any
classical stochastic channel `W`, `D_f(W p ‖ W q) ≤ D_f(p ‖ q)`. -/
theorem classicalFDiv_channel_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : κ → ι → ℝ} (hW_nn : ∀ i j, 0 ≤ W j i) (hW_sum : ∀ i, ∑ j, W j i = 1)
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0) :
    classicalFDiv f (applyClassicalChannel W p) (applyClassicalChannel W q) ≤
      classicalFDiv f p q := by
  have hq'_nn : ∀ j, 0 ≤ applyClassicalChannel W q j :=
    (isProbDist_applyClassicalChannel hW_nn hW_sum hq).1
  have hterm : ∀ j, f (applyClassicalChannel W p j / applyClassicalChannel W q j) *
      applyClassicalChannel W q j ≤ ∑ i, W j i * (f (p i / q i) * q i) := by
    intro j
    rcases eq_or_lt_of_le (hq'_nn j) with hq0 | hq_pos
    · have hp0 : applyClassicalChannel W p j = 0 :=
        applyClassicalChannel_eq_zero hW_nn hq hpq j hq0.symm
      rw [← hq0, hp0, zero_div, mul_zero]
      have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ mul_nonneg (hW_nn i j) (hq.1 i))).mp hq0.symm
      refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      rcases mul_eq_zero.mp (hsum0 i (Finset.mem_univ i)) with hW0 | hqi0
      · simp [hW0]
      · simp [hqi0]
    · set qj := applyClassicalChannel W q j
      set pj := applyClassicalChannel W p j
      let w : ι → ℝ := fun i ↦ W j i * q i / qj
      have hw_nn : ∀ i ∈ Finset.univ, 0 ≤ w i :=
        fun i _ ↦ div_nonneg (mul_nonneg (hW_nn i j) (hq.1 i)) hq_pos.le
      have hw_sum : ∑ i, w i = 1 := by
        calc ∑ i, W j i * q i / qj
            = (∑ i, W j i * q i) / qj := (Finset.sum_div ..).symm
          _ = qj / qj := rfl
          _ = 1 := div_self hq_pos.ne'
      have hw_mean : (∑ i, w i • (p i / q i)) = pj / qj := by
        calc ∑ i, w i • (p i / q i)
            = (∑ i, W j i * (q i * (p i / q i))) / qj := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [w, smul_eq_mul]
              ring
          _ = (∑ i, W j i * p i) / qj := by
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hqi : q i = 0
              · simp [hqi, hpq i hqi]
              · rw [mul_div_cancel₀ _ hqi]
          _ = pj / qj := rfl
      have hjensen := hf.map_sum_le hw_nn hw_sum
        (fun i _ ↦ div_nonneg (hp.1 i) (hq.1 i))
      rw [hw_mean] at hjensen
      have hmul := mul_le_mul_of_nonneg_right hjensen hq_pos.le
      refine hmul.trans_eq ?_
      calc (∑ i, w i • f (p i / q i)) * qj
          = ((∑ i, W j i * (f (p i / q i) * q i)) / qj) * qj := by
            congr 1
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [w, smul_eq_mul]
            ring
        _ = ∑ i, W j i * (f (p i / q i) * q i) := div_mul_cancel₀ _ hq_pos.ne'
  calc classicalFDiv f (applyClassicalChannel W p) (applyClassicalChannel W q)
      ≤ ∑ j, ∑ i, W j i * (f (p i / q i) * q i) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ i, ∑ j, W j i * (f (p i / q i) * q i) := Finset.sum_comm
    _ = ∑ i, (∑ j, W j i) * (f (p i / q i) * q i) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm
    _ = classicalFDiv f p q := by
        rw [classicalFDiv_def]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hW_sum i, one_mul]

end ClassicalFDiv

/-! ### Bridge to `InformationTheory.fDiv` -/

section MeasureBridge

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- Discrete measure on a finite measurable space induced by a weight vector `p : ι → ℝ`. -/
noncomputable def probMeasureOfDist {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (p : ι → ℝ) : Measure ι :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

/-- Definitional unfolding of `probMeasureOfDist`. -/
theorem probMeasureOfDist_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (p : ι → ℝ) :
    probMeasureOfDist p = ∑ i, ENNReal.ofReal (p i) • Measure.dirac i := by rfl

/-- Evaluation of `probMeasureOfDist p` on a singleton `{j}`. -/
@[simp, grind =]
theorem probMeasureOfDist_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : ι → ℝ) (j : ι) :
    probMeasureOfDist p {j} = ENNReal.ofReal (p j) := by
  classical
  rw [probMeasureOfDist_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- `probMeasureOfDist p` is a probability measure whenever `IsProbDist p`. -/
theorem isProbabilityMeasure_probMeasureOfDist {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (probMeasureOfDist p) := by
  refine ⟨?_⟩
  rw [probMeasureOfDist_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp.1 i), hp.2, ENNReal.ofReal_one]

/-- `probMeasureOfDist p` is absolutely continuous with respect to `probMeasureOfDist q`
whenever `q` is nonnegative and `q i = 0 → p i = 0` for all `i`. -/
theorem probMeasureOfDist_absolutelyContinuous {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hpq : ∀ i, q i = 0 → p i = 0) :
    probMeasureOfDist p ≪ probMeasureOfDist q := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  rw [probMeasureOfDist_def, finset_sum_measure_apply] at hs0 ⊢
  simp only [smul_apply, smul_eq_mul] at hs0 ⊢
  rw [Finset.sum_eq_zero_iff] at hs0 ⊢
  intro i hi
  rcases mul_eq_zero.mp (hs0 i hi) with hqi | hdir
  · have hq0 : q i = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hqi) (hq i)
    simp [hpq i hq0]
  · simp [hdir]

private lemma fDivShifted_of_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont : ContinuousWithinAt f (Set.Ioi 0) 0)
    {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    a * (t - 1) ≤ f t ∧
      InformationTheory.fDivShifted f a t = ENNReal.ofReal (f t - a * (t - 1)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hlin : Tendsto (fun s : ℝ ↦ a * (s - 1)) (𝓝[>] 0) (𝓝 (a * ((0 : ℝ) - 1))) := by
      have hc : Continuous (fun s : ℝ ↦ a * (s - 1)) := by fun_prop
      exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hle0 : a * ((0 : ℝ) - 1) ≤ f 0 :=
      le_of_tendsto_of_tendsto hlin hcont (eventually_nhdsWithin_of_forall fun s hs ↦ ha s hs)
    have hcont_sh :=
      ((InformationTheory.continuousOn_fDivShifted hf hf1 ha 0 le_rfl).tendsto).mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hcont_rhs : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (f s - a * (s - 1))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (f 0 - a * ((0 : ℝ) - 1)))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp (hcont.sub hlin)
    have hev : InformationTheory.fDivShifted f a =ᶠ[𝓝[>] 0]
        fun s : ℝ ↦ ENNReal.ofReal (f s - a * (s - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact InformationTheory.fDivShifted_of_pos f a hs
    exact ⟨hle0, tendsto_nhds_unique (hcont_sh.congr' hev) hcont_rhs⟩
  · exact ⟨ha t ht_pos, InformationTheory.fDivShifted_of_pos f a ht_pos⟩

/-- **Measure-theoretic `fDiv` bridge**: on a finite measurable space with measurable
singletons, `InformationTheory.fDiv f (probMeasureOfDist p) (probMeasureOfDist q)` equals
`ENNReal.ofReal (classicalFDiv f p q)` for any convex generator `f` on `(0, ∞)` with `f 1 = 0`
that is right-continuous at `0`. -/
theorem fDiv_probMeasureOfDist {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont : ContinuousWithinAt f (Set.Ioi 0) 0)
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0) :
    InformationTheory.fDiv f (probMeasureOfDist p) (probMeasureOfDist q) =
      ENNReal.ofReal (classicalFDiv f p q) := by
  let μ := probMeasureOfDist p
  let ν := probMeasureOfDist q
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_probMeasureOfDist hp
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_probMeasureOfDist hq
  have hμν : μ ≪ ν := probMeasureOfDist_absolutelyContinuous hq.1 hpq
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hμν, lintegral_fintype]
  have hterm : ∀ i : ι,
      InformationTheory.fDivShifted f a (μ.rnDeriv ν i).toReal * ν {i} =
        ENNReal.ofReal ((f (p i / q i) - a * (p i / q i - 1)) * q i) := by
    intro i
    rcases eq_or_lt_of_le (hq.1 i) with hqi0 | hqi_pos
    · have hνi : ν {i} = 0 := by simp [ν, ← hqi0]
      simp [hνi, ← hqi0]
    · have hνi_ne : ν {i} ≠ 0 := by
        simp [ν, ENNReal.ofReal_eq_zero, not_le.mpr hqi_pos]
      have hrn : (μ.rnDeriv ν i).toReal = p i / q i := by
        rw [Measure.rnDeriv_eq_measure_singleton_div hνi_ne (measure_ne_top ν {i}),
          ENNReal.toReal_div]
        simp [μ, ν, ENNReal.toReal_ofReal (hp.1 i), ENNReal.toReal_ofReal (hq.1 i)]
      obtain ⟨hle_i, hsh_i⟩ :=
        fDivShifted_of_nonneg hf hf1 hcont ha (div_nonneg (hp.1 i) (hq.1 i))
      rw [hrn, hsh_i]
      simp only [ν, probMeasureOfDist_singleton]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hle_i)]
  have hterm_nn : ∀ i ∈ Finset.univ, 0 ≤ (f (p i / q i) - a * (p i / q i - 1)) * q i := by
    intro i _
    obtain ⟨hle_i, _⟩ := fDivShifted_of_nonneg hf hf1 hcont ha (div_nonneg (hp.1 i) (hq.1 i))
    exact mul_nonneg (sub_nonneg.mpr hle_i) (hq.1 i)
  have hsum_eq : (∑ i, (f (p i / q i) - a * (p i / q i - 1)) * q i) = classicalFDiv f p q := by
    have hlin : (∑ i, (f (p i / q i) - a * (p i / q i - 1)) * q i) =
        classicalFDiv f p q - a * ((∑ i, (p i / q i) * q i) - ∑ i, q i) := by
      rw [classicalFDiv_def, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hp_rec : (∑ i, (p i / q i) * q i) = 1 := by
      calc (∑ i, (p i / q i) * q i)
          = ∑ i, p i := Finset.sum_congr rfl fun i _ ↦ by
            by_cases hqi : q i = 0
            · simp [hqi, hpq i hqi]
            · exact div_mul_cancel₀ _ hqi
        _ = 1 := hp.2
    rw [hlin, hp_rec, hq.2, sub_self, mul_zero, sub_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← ENNReal.ofReal_sum_of_nonneg hterm_nn, hsum_eq]

end MeasureBridge

/-! ### Classical total variation and $\chi^2$-divergence -/

section StandardDivergences

/-- Classical total variation (`ℓ¹`) distance `‖p - q‖₁ = ∑ i, |p i - q i|` between discrete
weight functions `p, q : ι → ℝ`. -/
def classicalTV {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, |p i - q i|

/-- Definitional unfolding of `classicalTV`. -/
theorem classicalTV_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    classicalTV p q = ∑ i, |p i - q i| := by rfl

/-- Total variation distance is nonnegative. -/
theorem classicalTV_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    0 ≤ classicalTV p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Total variation distance from a weight vector to itself is zero. -/
@[simp, grind =]
theorem classicalTV_self {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    classicalTV p p = 0 := by
  simp [classicalTV_def]

/-- Total variation distance is symmetric. -/
theorem classicalTV_comm {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    classicalTV p q = classicalTV q p := by
  rw [classicalTV_def, classicalTV_def]
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _

/-- Total variation distance vanishes if and only if the two weight vectors are equal. -/
@[simp, grind =]
theorem classicalTV_eq_zero_iff {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    classicalTV p q = 0 ↔ p = q := by
  rw [classicalTV_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero, funext_iff]

/-- Total variation distance between two probability distributions is at most `2`. -/
theorem classicalTV_le_two {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    classicalTV p q ≤ 2 := by
  calc classicalTV p q
      ≤ ∑ i, (p i + q i) := Finset.sum_le_sum fun i _ ↦ by
        calc |p i - q i|
            ≤ |p i| + |q i| := abs_sub _ _
          _ = p i + q i := by rw [abs_of_nonneg (hp.1 i), abs_of_nonneg (hq.1 i)]
    _ = (∑ i, p i) + ∑ i, q i := Finset.sum_add_distrib
    _ = 2 := by rw [hp.2, hq.2]; norm_num

/-- Total variation distance between probability distributions with `q i = 0 → p i = 0` is
strictly less than `2`. -/
theorem classicalTV_lt_two_of_ac {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0) :
    classicalTV p q < 2 := by
  have hex : ∃ i₀ : ι, 0 < p i₀ := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ i, p i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hp.1 i)
    linarith [hp.2]
  obtain ⟨i₀, hpi₀⟩ := hex
  have hqi₀ : 0 < q i₀ := lt_of_le_of_ne (hq.1 i₀) (fun h ↦ hpi₀.ne' (hpq i₀ h.symm))
  have hlt : ∑ i, |p i - q i| < ∑ i, (p i + q i) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · calc |p i - q i|
          ≤ |p i| + |q i| := abs_sub _ _
        _ = p i + q i := by rw [abs_of_nonneg (hp.1 i), abs_of_nonneg (hq.1 i)]
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [classicalTV_def]
  calc ∑ i, |p i - q i|
      < ∑ i, (p i + q i) := hlt
    _ = (∑ i, p i) + ∑ i, q i := Finset.sum_add_distrib
    _ = 2 := by rw [hp.2, hq.2]; norm_num

/-- Total variation distance coincides with the classical $f$-divergence generated by
`f(x) = |x - 1|` whenever `q` is nonnegative and `q i = 0 → p i = 0`. -/
theorem classicalFDiv_abs_sub_one {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, q i = 0 → p i = 0) :
    classicalFDiv (fun x ↦ |x - 1|) p q = classicalTV p q := by
  rw [classicalFDiv_def, classicalTV_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hq i) with hqi0 | hqi_pos
  · simp [← hqi0, hpq i hqi0.symm]
  · calc |p i / q i - 1| * q i
        = |p i / q i - 1| * |q i| := by rw [abs_of_pos hqi_pos]
      _ = |(p i / q i - 1) * q i| := (abs_mul _ _).symm
      _ = |p i - q i| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hqi_pos.ne']

/-- Classical Pearson $\chi^2$-divergence `χ²(p ‖ q) = ∑ i, (p i - q i) ^ 2 / q i` between
discrete weight functions `p, q : ι → ℝ`. -/
noncomputable def classicalChiSq {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, (p i - q i) ^ 2 / q i

/-- Definitional unfolding of `classicalChiSq`. -/
theorem classicalChiSq_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    classicalChiSq p q = ∑ i, (p i - q i) ^ 2 / q i := by rfl

/-- Pearson $\chi^2$-divergence is nonnegative whenever `q` is entrywise nonnegative. -/
theorem classicalChiSq_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    0 ≤ classicalChiSq p q :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hq i)

/-- Pearson $\chi^2$-divergence from a weight vector to itself is zero. -/
@[simp, grind =]
theorem classicalChiSq_self {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    classicalChiSq p p = 0 := by
  simp [classicalChiSq_def]

/-- Expansion `χ²(p ‖ q) = ∑ i, p i ^ 2 / q i - 1` for probability distributions with
`q i = 0 → p i = 0`. -/
theorem classicalChiSq_eq_sum_sq_div_sub_one {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0) :
    classicalChiSq p q = (∑ i, p i ^ 2 / q i) - 1 := by
  rw [classicalChiSq_def]
  have hterm : ∑ i, (p i - q i) ^ 2 / q i = ∑ i, (p i ^ 2 / q i - 2 * p i + q i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hqi : q i = 0
    · simp [hqi, hpq i hqi]
    · field_simp [hqi]
      ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

/-- Pearson $\chi^2$-divergence coincides with the classical $f$-divergence generated by
`f(x) = x ^ 2 - 1` for probability distributions with `q i = 0 → p i = 0`. -/
theorem classicalFDiv_sq_sub_one {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0) :
    classicalFDiv (fun x ↦ x ^ 2 - 1) p q = classicalChiSq p q := by
  rw [classicalFDiv_def, classicalChiSq_eq_sum_sq_div_sub_one hp hq hpq]
  have hterm : ∑ i, ((p i / q i) ^ 2 - 1) * q i = ∑ i, (p i ^ 2 / q i - q i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hqi : q i = 0
    · simp [hqi]
    · field_simp [hqi]
  rw [hterm, Finset.sum_sub_distrib, hq.2]

/-- Pearson $\chi^2$-divergence coincides unconditionally with the classical $f$-divergence
generated by `f(x) = (x - 1) ^ 2`. -/
theorem classicalFDiv_sub_one_sq {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    classicalFDiv (fun x ↦ (x - 1) ^ 2) p q = classicalChiSq p q := by
  rw [classicalFDiv_def, classicalChiSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hqi : q i = 0
  · simp [hqi]
  · field_simp [hqi]

end StandardDivergences

/-! ### Nishiyama–Sason improved classical $\chi^2$-Pinsker inequality -/

section NishiyamaSason

private lemma sum_filter_le_sub_eq_half_tv {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ q i ≤ p i), (p i - q i) = classicalTV p q / 2 := by
  classical
  have hdiff : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i ≤ p i)
    (fun i ↦ p i - q i)
  rw [hdiff] at hsplit
  have htv_split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i ≤ p i)
    (fun i ↦ |p i - q i|)
  have hA : ∑ i ∈ Finset.univ.filter (fun i ↦ q i ≤ p i), |p i - q i| =
      ∑ i ∈ Finset.univ.filter (fun i ↦ q i ≤ p i), (p i - q i) :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
  have hB : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i ≤ p i), |p i - q i| =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i ≤ p i), -(p i - q i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hi).2)), neg_sub]
  rw [classicalTV_def, ← htv_split, hA, hB, Finset.sum_neg_distrib]
  linarith

private lemma sum_filter_not_le_sub_eq_half_tv {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i ≤ p i), (q i - p i) = classicalTV p q / 2 := by
  classical
  have hdiff : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i ≤ p i)
    (fun i ↦ p i - q i)
  rw [hdiff] at hsplit
  have hneg : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i ≤ p i), (q i - p i) =
      -(∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i ≤ p i), (p i - q i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [sum_filter_le_sub_eq_half_tv hp hq]

/-- **Classical $\chi^2$-Pinsker inequality**: `‖p - q‖₁ ^ 2 ≤ χ²(p ‖ q)` for a probability
distribution `q` and any `p` with `q i = 0 → p i = 0`. -/
theorem classicalTV_sq_le_classicalChiSq {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0) :
    (classicalTV p q) ^ 2 ≤ classicalChiSq p q := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i ↦ |p i - q i|) (f := fun i ↦ (p i - q i) ^ 2 / q i) (g := q)
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hq.1 i)) (fun i _ ↦ hq.1 i)
    (fun i _ ↦ by
      rw [sq_abs]
      by_cases hqi : q i = 0
      · simp [hqi, hpq i hqi]
      · rw [div_mul_cancel₀ _ hqi])
  rwa [hq.2, mul_one] at hcs

/-- **Nishiyama–Sason improved classical $\chi^2$-Pinsker inequality** (piecewise form): for
probability distributions `p, q` with `q i = 0 → p i = 0`, `χ²(p ‖ q)` is bounded below by
`‖p - q‖₁ ^ 2` when `‖p - q‖₁ ≤ 1`, and by `‖p - q‖₁ / (2 - ‖p - q‖₁)` when `1 < ‖p - q‖₁`. -/
theorem nishiyama_sason_chiSq {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0) :
    (if classicalTV p q ≤ 1 then (classicalTV p q) ^ 2
      else classicalTV p q / (2 - classicalTV p q)) ≤ classicalChiSq p q := by
  classical
  split_ifs with htv
  · exact classicalTV_sq_le_classicalChiSq hq hpq
  · push Not at htv
    set V := classicalTV p q
    have hV_lt2 : V < 2 := classicalTV_lt_two_of_ac hp hq hpq
    have h2subV_pos : 0 < 2 - V := sub_pos.mpr hV_lt2
    set A := Finset.univ.filter (fun i ↦ q i ≤ p i)
    set B := Finset.univ.filter (fun i ↦ ¬ q i ≤ p i)
    set QA := ∑ i ∈ A, q i
    set QB := ∑ i ∈ B, q i
    have hQ_sum : QA + QB = 1 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i ≤ p i) q).trans hq.2
    have hQB_eq : QB = 1 - QA := by linarith
    have hA_diff : ∑ i ∈ A, (p i - q i) = V / 2 := sum_filter_le_sub_eq_half_tv hp hq
    have hB_diff : ∑ i ∈ B, (q i - p i) = V / 2 := sum_filter_not_le_sub_eq_half_tv hp hq
    have hV2_pos : 0 < V / 2 := by linarith
    have hQA_pos : 0 < QA := by
      have hex : ∃ i ∈ A, 0 < p i - q i := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ i ∈ A, (p i - q i) ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨i₀, hi₀A, hi₀_pos⟩ := hex
      have hqi₀_pos : 0 < q i₀ :=
        lt_of_le_of_ne (hq.1 i₀) (fun h ↦ by linarith [hpq i₀ h.symm])
      exact hqi₀_pos.trans_le (Finset.single_le_sum (fun i _ ↦ hq.1 i) hi₀A)
    have hQA_le : QA ≤ 1 - V / 2 := by
      have hB_le : V / 2 ≤ QB := by
        rw [← hB_diff]
        exact Finset.sum_le_sum fun i _ ↦ by linarith [hp.1 i]
      linarith
    have hQB_pos : 0 < 1 - QA := by linarith
    have hcsA : (V / 2) ^ 2 ≤ (∑ i ∈ A, (p i - q i) ^ 2 / q i) * QA := by
      rw [← hA_diff]
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul A
        (r := fun i ↦ p i - q i) (f := fun i ↦ (p i - q i) ^ 2 / q i) (g := q)
        (fun i _ ↦ div_nonneg (sq_nonneg _) (hq.1 i)) (fun i _ ↦ hq.1 i)
        (fun i _ ↦ by
          by_cases hqi : q i = 0
          · simp [hqi, hpq i hqi]
          · rw [div_mul_cancel₀ _ hqi])
    have hcsB : (V / 2) ^ 2 ≤ (∑ i ∈ B, (p i - q i) ^ 2 / q i) * (1 - QA) := by
      rw [← hB_diff, ← hQB_eq]
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul B
        (r := fun i ↦ q i - p i) (f := fun i ↦ (p i - q i) ^ 2 / q i) (g := q)
        (fun i _ ↦ div_nonneg (sq_nonneg _) (hq.1 i)) (fun i _ ↦ hq.1 i)
        (fun i _ ↦ by
          have hsq : (q i - p i) ^ 2 = (p i - q i) ^ 2 := by ring
          rw [hsq]
          by_cases hqi : q i = 0
          · simp [hqi, hpq i hqi]
          · rw [div_mul_cancel₀ _ hqi])
    have hdivA : (V / 2) ^ 2 / QA ≤ ∑ i ∈ A, (p i - q i) ^ 2 / q i :=
      (div_le_iff₀ hQA_pos).mpr hcsA
    have hdivB : (V / 2) ^ 2 / (1 - QA) ≤ ∑ i ∈ B, (p i - q i) ^ 2 / q i :=
      (div_le_iff₀ hQB_pos).mpr hcsB
    have hchi_split :
        (∑ i ∈ A, (p i - q i) ^ 2 / q i) + ∑ i ∈ B, (p i - q i) ^ 2 / q i = classicalChiSq p q :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i ≤ p i)
        (fun i ↦ (p i - q i) ^ 2 / q i)
    have hsum_div : (V / 2) ^ 2 / QA + (V / 2) ^ 2 / (1 - QA) =
        (V ^ 2 / 4) / (QA * (1 - QA)) := by
      field_simp [hQA_pos.ne', hQB_pos.ne']
      ring
    have hprod_le : QA * (1 - QA) ≤ (1 - V / 2) * (V / 2) := by
      have hid : (1 - V / 2) * (V / 2) - QA * (1 - QA) =
          (1 - V / 2 - QA) * ((V - 1) + (1 - V / 2 - QA)) := by ring
      have hd : 0 ≤ 1 - V / 2 - QA := sub_nonneg.mpr hQA_le
      have hfac : 0 ≤ (1 - V / 2 - QA) * ((V - 1) + (1 - V / 2 - QA)) :=
        mul_nonneg hd (add_nonneg (sub_nonneg.mpr htv.le) hd)
      linarith
    have hV_eq : V / (2 - V) = (V ^ 2 / 4) / ((1 - V / 2) * (V / 2)) := by
      have h1V2 : 1 - V / 2 ≠ 0 := by linarith
      field_simp [h2subV_pos.ne', h1V2, hV2_pos.ne']
      ring
    calc V / (2 - V)
        = (V ^ 2 / 4) / ((1 - V / 2) * (V / 2)) := hV_eq
      _ ≤ (V ^ 2 / 4) / (QA * (1 - QA)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hQA_pos hQB_pos) hprod_le
      _ = (V / 2) ^ 2 / QA + (V / 2) ^ 2 / (1 - QA) := hsum_div.symm
      _ ≤ (∑ i ∈ A, (p i - q i) ^ 2 / q i) + ∑ i ∈ B, (p i - q i) ^ 2 / q i :=
          add_le_add hdivA hdivB
      _ = classicalChiSq p q := hchi_split

/-- **Nishiyama–Sason improved classical $\chi^2$-Pinsker inequality (small total variation)**:
when `‖p - q‖₁ ≤ 1`, `‖p - q‖₁ ^ 2 ≤ χ²(p ‖ q)`. -/
theorem nishiyama_sason_chiSq_le {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0)
    (htv : classicalTV p q ≤ 1) :
    (classicalTV p q) ^ 2 ≤ classicalChiSq p q := by
  simpa [htv] using nishiyama_sason_chiSq hp hq hpq

/-- **Nishiyama–Sason improved classical $\chi^2$-Pinsker inequality (large total variation)**:
when `1 < ‖p - q‖₁`, `‖p - q‖₁ / (2 - ‖p - q‖₁) ≤ χ²(p ‖ q)`. -/
theorem nishiyama_sason_chiSq_ge {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : ∀ i, q i = 0 → p i = 0)
    (htv : 1 < classicalTV p q) :
    classicalTV p q / (2 - classicalTV p q) ≤ classicalChiSq p q := by
  simpa [not_le.mpr htv] using nishiyama_sason_chiSq hp hq hpq

end NishiyamaSason

/-! ### Binette's classical reverse Pinsker inequality and ternary sharpness witness -/

section BinetteReversePinsker

/-- **Binette's classical reverse Pinsker inequality**: for any convex generator `f` on `[0, ∞)`
with `f 1 = 0`, probability distributions `p, q` with `q > 0` everywhere, and bounds `0 ≤ m ≤ M`
bracketing `p i / q i` (with `p = q` or `m < 1 < M`),
`D_f(p ‖ q) ≤ (‖p - q‖₁ / 2) * (f m / (1 - m) + f M / (M - 1))`. -/
theorem binette_reverse_pinsker {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ i, 0 < q i) {m M : ℝ} (hm : 0 ≤ m)
    (hmM : ∀ i, m ≤ p i / q i ∧ p i / q i ≤ M) (hcase : p = q ∨ (m < 1 ∧ 1 < M)) :
    classicalFDiv f p q ≤ (classicalTV p q / 2) * (f m / (1 - m) + f M / (M - 1)) := by
  classical
  rcases hcase with rfl | ⟨hm1, h1M⟩
  · simp [hf1]
  · have hm_mem : m ∈ Set.Ici (0 : ℝ) := hm
    have h1_mem : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := zero_le_one
    have hM_mem : M ∈ Set.Ici (0 : ℝ) := zero_le_one.trans h1M.le
    have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
    have hM1_pos : 0 < M - 1 := sub_pos.mpr h1M
    have hlow : ∀ {x : ℝ}, m ≤ x → x ≤ 1 → f x ≤ (1 - x) * (f m / (1 - m)) := by
      intro x hmx hx1
      set u := (1 - x) / (1 - m)
      set v := (x - m) / (1 - m)
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx1) h1m_pos.le
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hmx) h1m_pos.le
      have huv : u + v = 1 := by
        dsimp [u, v]
        rw [← add_div, show 1 - x + (x - m) = 1 - m by ring, div_self h1m_pos.ne']
      have hcomb : u • m + v • (1 : ℝ) = x := by
        simp only [u, v, smul_eq_mul]
        field_simp [h1m_pos.ne']
        ring
      have hcvx := hf.2 hm_mem h1_mem hu hv huv
      rw [hcomb, hf1] at hcvx
      simp only [smul_eq_mul, mul_zero, add_zero] at hcvx
      exact hcvx.trans_eq (by dsimp [u]; ring)
    have hhigh : ∀ {x : ℝ}, 1 ≤ x → x ≤ M → f x ≤ (x - 1) * (f M / (M - 1)) := by
      intro x h1x hxM
      set u := (M - x) / (M - 1)
      set v := (x - 1) / (M - 1)
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxM) hM1_pos.le
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr h1x) hM1_pos.le
      have huv : u + v = 1 := by
        dsimp [u, v]
        rw [← add_div, show M - x + (x - 1) = M - 1 by ring, div_self hM1_pos.ne']
      have hcomb : u • (1 : ℝ) + v • M = x := by
        simp only [u, v, smul_eq_mul]
        field_simp [hM1_pos.ne']
        ring
      have hcvx := hf.2 h1_mem hM_mem hu hv huv
      rw [hcomb, hf1] at hcvx
      simp only [smul_eq_mul, mul_zero, zero_add] at hcvx
      exact hcvx.trans_eq (by dsimp [v]; ring)
    set A := Finset.univ.filter (fun i ↦ p i ≤ q i)
    set B := Finset.univ.filter (fun i ↦ ¬ p i ≤ q i)
    have hA_term : ∑ i ∈ A, f (p i / q i) * q i ≤
        (∑ i ∈ A, (q i - p i)) * (f m / (1 - m)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hle : p i ≤ q i := (Finset.mem_filter.mp hi).2
      have hdiv_le : p i / q i ≤ 1 := (div_le_one (hq_pos i)).mpr hle
      have hmul := mul_le_mul_of_nonneg_right (hlow (hmM i).1 hdiv_le) (hq_pos i).le
      refine hmul.trans_eq ?_
      have hcancel : (1 - p i / q i) * q i = q i - p i := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (hq_pos i).ne']
      calc (1 - p i / q i) * (f m / (1 - m)) * q i
          = ((1 - p i / q i) * q i) * (f m / (1 - m)) := by ring
        _ = (q i - p i) * (f m / (1 - m)) := by rw [hcancel]
    have hB_term : ∑ i ∈ B, f (p i / q i) * q i ≤
        (∑ i ∈ B, (p i - q i)) * (f M / (M - 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hgt : q i < p i := not_le.mp (Finset.mem_filter.mp hi).2
      have h1_le : 1 ≤ p i / q i := (one_le_div (hq_pos i)).mpr hgt.le
      have hmul := mul_le_mul_of_nonneg_right (hhigh h1_le (hmM i).2) (hq_pos i).le
      refine hmul.trans_eq ?_
      have hcancel : (p i / q i - 1) * q i = p i - q i := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (hq_pos i).ne']
      calc (p i / q i - 1) * (f M / (M - 1)) * q i
          = ((p i / q i - 1) * q i) * (f M / (M - 1)) := by ring
        _ = (p i - q i) * (f M / (M - 1)) := by rw [hcancel]
    have hA_tv : ∑ i ∈ A, (q i - p i) = classicalTV p q / 2 := by
      rw [classicalTV_comm p q]
      exact sum_filter_le_sub_eq_half_tv hq hp
    have hB_tv : ∑ i ∈ B, (p i - q i) = classicalTV p q / 2 := by
      rw [classicalTV_comm p q]
      exact sum_filter_not_le_sub_eq_half_tv hq hp
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ p i ≤ q i)
      (fun i ↦ f (p i / q i) * q i)
    rw [classicalFDiv_def, ← hsplit]
    calc (∑ i ∈ A, f (p i / q i) * q i) + ∑ i ∈ B, f (p i / q i) * q i
        ≤ (∑ i ∈ A, (q i - p i)) * (f m / (1 - m)) +
            (∑ i ∈ B, (p i - q i)) * (f M / (M - 1)) := add_le_add hA_term hB_term
      _ = (classicalTV p q / 2) * (f m / (1 - m)) +
            (classicalTV p q / 2) * (f M / (M - 1)) := by rw [hA_tv, hB_tv]
      _ = (classicalTV p q / 2) * (f m / (1 - m) + f M / (M - 1)) := by ring

/-- **Binette's classical reverse Pinsker inequality** in terms of the minimum and maximum
likelihood ratios `m = min_i (p i / q i)` and `M = max_i (p i / q i)`. -/
theorem binette_reverse_pinsker_min_max {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hq_pos : ∀ i, 0 < q i) :
    let m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p i / q i)
    let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i / q i)
    classicalFDiv f p q ≤ (classicalTV p q / 2) * (f m / (1 - m) + f M / (M - 1)) := by
  intro m M
  have hm_nn : 0 ≤ m :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ div_nonneg (hp.1 i) (hq.1 i)
  have hmM : ∀ i, m ≤ p i / q i ∧ p i / q i ≤ M := fun i ↦
    ⟨Finset.inf'_le (fun j ↦ p j / q j) (Finset.mem_univ i),
     Finset.le_sup' (fun j ↦ p j / q j) (Finset.mem_univ i)⟩
  have hm_le1 : m ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hlt_sum : ∑ i, q i < ∑ i, p i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
        simpa using (lt_div_iff₀ (hq_pos i)).mp (hgt.trans_le (hmM i).1)
    linarith [hp.2, hq.2]
  have h1_leM : 1 ≤ M := by
    by_contra hlt
    push Not at hlt
    have hlt_sum : ∑ i, p i < ∑ i, q i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
        simpa using (div_lt_iff₀ (hq_pos i)).mp ((hmM i).2.trans_lt hlt)
    linarith [hp.2, hq.2]
  have hcase : p = q ∨ (m < 1 ∧ 1 < M) := by
    by_cases hm_eq : m = 1
    · left
      ext i
      have hdiff0 : ∑ j, (p j - q j) = 0 := by
        rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        sub_nonneg.mpr ((one_le_div (hq_pos j)).mp (hm_eq ▸ (hmM j).1)))).mp hdiff0 i
        (Finset.mem_univ i)
      linarith
    · by_cases hM_eq : M = 1
      · left
        ext i
        have hdiff0 : ∑ j, (q j - p j) = 0 := by
          rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
          sub_nonneg.mpr ((div_le_one (hq_pos j)).mp ((hmM j).2.trans_eq hM_eq)))).mp hdiff0 i
          (Finset.mem_univ i)
        linarith
      · exact Or.inr ⟨lt_of_le_of_ne hm_le1 hm_eq, lt_of_le_of_ne h1_leM (Ne.symm hM_eq)⟩
  exact binette_reverse_pinsker hf hf1 hp hq hq_pos hm_nn hmM hcase

/-- **Binette's ternary sharpness witness**: on `Fin 3`, the distributions
`p = ![1 / 6, 1 / 3, 1 / 2]` and `q = ![1 / 3, 1 / 3, 1 / 3]` satisfy `m = 1 / 2`, `M = 3 / 2`,
`‖p - q‖₁ = 1 / 3`, and achieve exact equality in Binette's reverse Pinsker inequality for
every function `f : ℝ → ℝ` with `f 1 = 0`. -/
theorem binette_ternary_equality_witness :
    let p : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    IsProbDist p ∧
      IsProbDist q ∧
      (∀ i, 0 < q i) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p i / q i) = 1 / 2 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i / q i) = 3 / 2 ∧
      classicalTV p q = 1 / 3 ∧
      ∀ f : ℝ → ℝ, f 1 = 0 →
        classicalFDiv f p q =
          (classicalTV p q / 2) * (f (1 / 2) / (1 - 1 / 2) + f (3 / 2) / (3 / 2 - 1)) := by
  intro p q
  have hp0 : p 0 = 1 / 6 := rfl
  have hp1 : p 1 = 1 / 3 := rfl
  have hp2 : p 2 = 1 / 2 := rfl
  have hq0 : q 0 = 1 / 3 := rfl
  have hq1 : q 1 = 1 / 3 := rfl
  have hq2 : q 2 = 1 / 3 := rfl
  have hp : IsProbDist p := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [hp0, hp1, hp2]
    · rw [Fin.sum_univ_three, hp0, hp1, hp2]
      norm_num
  have hq : IsProbDist q := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [hq0, hq1, hq2]
    · rw [Fin.sum_univ_three, hq0, hq1, hq2]
      norm_num
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [hq0, hq1, hq2]
  have hm : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p i / q i) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine (Finset.inf'_le (fun i ↦ p i / q i) (Finset.mem_univ (0 : Fin 3))).trans_eq ?_
      rw [hp0, hq0]
      norm_num
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [hp0, hp1, hp2, hq0, hq1, hq2]
  have hM : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i / q i) = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [hp0, hp1, hp2, hq0, hq1, hq2]
    · refine le_trans ?_ (Finset.le_sup' (fun i ↦ p i / q i) (Finset.mem_univ (2 : Fin 3)))
      rw [hp2, hq2]
      norm_num
  have htv : classicalTV p q = 1 / 3 := by
    rw [classicalTV_def, Fin.sum_univ_three, hp0, hp1, hp2, hq0, hq1, hq2]
    norm_num
  refine ⟨hp, hq, hq_pos, hm, hM, htv, fun f hf1 ↦ ?_⟩
  rw [classicalFDiv_def, Fin.sum_univ_three, htv, hp0, hp1, hp2, hq0, hq1, hq2]
  have hr0 : (1 / 6 : ℝ) / (1 / 3) = 1 / 2 := by norm_num
  have hr1 : (1 / 3 : ℝ) / (1 / 3) = 1 := by norm_num
  have hr2 : (1 / 2 : ℝ) / (1 / 3) = 3 / 2 := by norm_num
  rw [hr0, hr1, hr2, hf1]
  ring

end BinetteReversePinsker

end Papers.arxiv_2501_14340
