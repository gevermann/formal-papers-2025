module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.InstabilityTheorem
public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.BoundedMeanProjection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Table 2 KL-Based UCB Algorithms, Pinsker Bounds, and Anytime-KL-UCB-SWITCH Instability

This module formalizes the KL-based UCB algorithms in Table 2 (`tabtwo:upd-rule`), the quadratic
Pinsker mean condition (`eqn-pinsker`), `cor:instab-Table-2`, and Appendix E's unconditional
two-envelope instability argument for Anytime-KL-UCB-SWITCH from `arXiv:2511.18750v1` (`main.tex`):

* `HasKLMeanPinsker`, `klIndex`: canonical `ℝ≥0∞`-valued Pinsker condition on a mean domain `I`
  and the KL-UCB index `sup {q ∈ I | kl m q ≤ ofReal r}` together with its sandwich bounds and
  measurability from monotonicity on `I`.
* Canonical distribution classes satisfying `HasKLMeanPinsker`:
  - `bernoulliKL`: Bernoulli KL on `[0, 1]` with constant `c = 2`, plus measurability of `klIndex`.
  - General `[0, 1]`-supported probability measures (`klDiv` and `klInfEq`) with constant `c = 2`,
    together with `μ ∈ (0, 1)` and `1`-sub-Gaussianity from positive variance.
  - `expFamilyKL`: canonical 1-parameter exponential families with uniform variance upper bound
    `V_max` on convex `Θ ⊆ interior (integrableExpSet X μ)`, with constant `c = 1 / (2 * V_max)`,
    measurability of `klIndex`, and interior mean-neighborhood containment.
* Table 2 UCB policies: `ucbKLMOSS`, `ucbKLUCBpp`, `ucbKLSwitch`, `ucbAnytimeKLSwitch`, and the
  upper envelope `ucbAnytimeKLSwitchUpper`.
* Instability corollaries (`cor:instab-Table-2`): abstract `HasKLMeanPinsker`, `[0, 1]`-supported,
  and exponential-family instability theorems for all four Table 2 algorithms, with
  `cor_instab_AnytimeKLSwitch` proved unconditionally via `thm_anytime_instability`.

## Source correspondence

* `tabtwo:upd-rule` (`main.tex:394-442`): `ucbKLMOSS`, `ucbKLUCBpp`, `ucbKLSwitch`,
  `ucbAnytimeKLSwitch`, `phiAnytime`
* `eqn-pinsker` (`main.tex:631-635`): `HasKLMeanPinsker`, `hasKLMeanPinsker_bernoulliKL`,
  `hasKLMeanPinsker_klDiv_Icc`, `hasKLMeanPinsker_klInfEq_Icc`, `hasKLMeanPinsker_expFamilyKL`
* `cor:instab-Table-2` (`main.tex:643-646`): `cor_instab_KLMOSS`, `cor_instab_KLUCBpp`,
  `cor_instab_KLSwitch`, `cor_instab_AnytimeKLSwitch` (and bounded `[0, 1]` / exponential-family
  specializations)
* Appendix E, Anytime-KL-UCB-SWITCH (`main.tex:1910-1944`): `ucbAnytimeKLSwitchUpper`,
  `ucbAnytimeKLSwitch_le_upper`, `cor_instab_AnytimeKLSwitch`

## Formalization notes

* In `main.tex:1933`, the upper envelope `U^{(1)}_a(t)` uses coefficient `1` in front of
  `ϕ(T / n_{a,t}) / n_{a,t}`, silently assuming `c ≥ 1` in `(eqn-pinsker)` (which holds for
  `[0, 1]`-supported rewards with `c = 2`, but can fail for exponential families with large
  variance `V_max > 1 / 2`). Here `ucbAnytimeKLSwitchUpper c` uses `max (1 / c) (1 / 2)`, which
  validly dominates both branches for every `c > 0`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section KLMeanPinsker

/-- Quadratic Pinsker condition (`eqn-pinsker`, `main.tex:631-633`) on an `ℝ≥0∞`-valued
divergence `kl : ℝ → ℝ → ℝ≥0∞` over mean domain `I : Set ℝ`. -/
def HasKLMeanPinsker (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) (c : ℝ) : Prop :=
  0 < c ∧ (∀ m ∈ I, kl m m = 0) ∧ ∀ m ∈ I, ∀ q ∈ I, ENNReal.ofReal (c * (m - q) ^ 2) ≤ kl m q

theorem hasKLMeanPinsker_iff (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) (c : ℝ) :
    HasKLMeanPinsker I kl c ↔
      0 < c ∧ (∀ m ∈ I, kl m m = 0) ∧
        ∀ m ∈ I, ∀ q ∈ I, ENNReal.ofReal (c * (m - q) ^ 2) ≤ kl m q := by
  rfl

/-- KL-UCB index `sup {q ∈ I | kl m q ≤ ENNReal.ofReal r}` (`tabtwo:upd-rule`,
`main.tex:406-430`). -/
noncomputable def klIndex (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) (m r : ℝ) : ℝ :=
  sSup {q ∈ I | kl m q ≤ ENNReal.ofReal r}

theorem klIndex_def (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) (m r : ℝ) :
    klIndex I kl m r = sSup {q ∈ I | kl m q ≤ ENNReal.ofReal r} := by
  rfl

private lemma klIndex_mem_upperBound {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c : ℝ}
    (hpin : HasKLMeanPinsker I kl c) {m r : ℝ} (hm : m ∈ I) (hr : 0 ≤ r)
    {q : ℝ} (hq : q ∈ {q ∈ I | kl m q ≤ ENNReal.ofReal r}) :
    q ≤ m + √(r / c) := by
  have hc : 0 < c := hpin.1
  have hle : ENNReal.ofReal (c * (m - q) ^ 2) ≤ ENNReal.ofReal r :=
    (hpin.2.2 m hm q hq.1).trans hq.2
  have hr_le : c * (m - q) ^ 2 ≤ r := (ENNReal.ofReal_le_ofReal_iff hr).mp hle
  have hsq : (q - m) ^ 2 ≤ r / c := by
    rw [le_div_iff₀ hc]
    linarith [show (q - m) ^ 2 * c = c * (m - q) ^ 2 by ring]
  have hdiff : q - m ≤ √(r / c) := by
    calc q - m ≤ √((q - m) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ √(r / c) := Real.sqrt_le_sqrt hsq
  linarith

private lemma bddAbove_klIndex_set {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c : ℝ}
    (hpin : HasKLMeanPinsker I kl c) {m r : ℝ} (hm : m ∈ I) (hr : 0 ≤ r) :
    BddAbove {q ∈ I | kl m q ≤ ENNReal.ofReal r} :=
  ⟨m + √(r / c), fun _ hq ↦ klIndex_mem_upperBound hpin hm hr hq⟩

/-- Lower bound of the KL-UCB index: `m ≤ klIndex I kl m r` for `m ∈ I` and `0 ≤ r`. -/
theorem le_klIndex_of_hasKLMeanPinsker {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c : ℝ}
    (hpin : HasKLMeanPinsker I kl c) {m r : ℝ} (hm : m ∈ I) (hr : 0 ≤ r) :
    m ≤ klIndex I kl m r := by
  rw [klIndex_def]
  exact le_csSup (bddAbove_klIndex_set hpin hm hr) ⟨hm, by rw [hpin.2.1 m hm]; exact zero_le⟩

/-- Upper bound of the KL-UCB index under `HasKLMeanPinsker`: `klIndex I kl m r ≤ m + √(r / c)`.
-/
theorem klIndex_le_of_hasKLMeanPinsker {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c : ℝ}
    (hpin : HasKLMeanPinsker I kl c) {m r : ℝ} (hm : m ∈ I) (hr : 0 ≤ r) :
    klIndex I kl m r ≤ m + √(r / c) := by
  rw [klIndex_def]
  have hne : ({q ∈ I | kl m q ≤ ENNReal.ofReal r}).Nonempty :=
    ⟨m, hm, by rw [hpin.2.1 m hm]; exact zero_le⟩
  exact csSup_le hne fun _ hq ↦ klIndex_mem_upperBound hpin hm hr hq

/-- Monotonicity of `m ↦ klIndex I kl m r` on `I` when `kl` is antitone in its left argument on
`m₁ ≤ m₂ ≤ q`. -/
theorem klIndex_mono_left_of_kl_anti {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c : ℝ}
    (hpin : HasKLMeanPinsker I kl c) {r : ℝ} (hr : 0 ≤ r)
    (hanti : ∀ m₁ ∈ I, ∀ m₂ ∈ I, ∀ q ∈ I, m₁ ≤ m₂ → m₂ ≤ q → kl m₂ q ≤ kl m₁ q) :
    MonotoneOn (fun m ↦ klIndex I kl m r) I := by
  intro m₁ hm₁ m₂ hm₂ hm₁₂
  dsimp only
  rw [klIndex_def, klIndex_def]
  have hne₁ : ({q ∈ I | kl m₁ q ≤ ENNReal.ofReal r}).Nonempty :=
    ⟨m₁, hm₁, by rw [hpin.2.1 m₁ hm₁]; exact zero_le⟩
  have hm₂_mem : m₂ ∈ {q ∈ I | kl m₂ q ≤ ENNReal.ofReal r} :=
    ⟨hm₂, by rw [hpin.2.1 m₂ hm₂]; exact zero_le⟩
  have hbdd₂ := bddAbove_klIndex_set hpin hm₂ hr
  refine csSup_le hne₁ fun q hq ↦ ?_
  rcases le_or_gt q m₂ with hqm₂ | hm₂q
  · exact hqm₂.trans (le_csSup hbdd₂ hm₂_mem)
  · exact le_csSup hbdd₂ ⟨hq.1, (hanti m₁ hm₁ m₂ hm₂ q hq.1 hm₁₂ hm₂q.le).trans hq.2⟩

/-- Any function on `ℝ` that is monotone on a measurable set `I` and vanishes outside `I` is
measurable. -/
theorem measurable_of_monotoneOn_of_outside_zero {I : Set ℝ} (hI : MeasurableSet I)
    {f : ℝ → ℝ} (hmono : MonotoneOn f I) (hout : ∀ x ∉ I, f x = 0) :
    Measurable f := by
  refine measurable_of_Iic fun a ↦ ?_
  let A : Set ℝ := {x ∈ I | f x ≤ a}
  have hsplit : f ⁻¹' Set.Iic a = A ∪ {x ∈ Iᶜ | f x ≤ a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_compl_iff, A]
    tauto
  have hA_meas : MeasurableSet A := by
    by_cases hAne : A.Nonempty
    · by_cases hbdd : BddAbove A
      · let s : ℝ := sSup A
        by_cases hs : s ∈ A
        · have hEq : A = I ∩ Set.Iic s := by
            refine Set.Subset.antisymm (fun x hx ↦ ⟨hx.1, le_csSup hbdd hx⟩) ?_
            rintro x ⟨hxI, hxs⟩
            exact ⟨hxI, (hmono hxI hs.1 hxs).trans hs.2⟩
          rw [hEq]; exact hI.inter measurableSet_Iic
        · have hEq : A = I ∩ Set.Iio s := by
            refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
            · exact ⟨hx.1, lt_of_le_of_ne (le_csSup hbdd hx) fun hxeq ↦ hs (hxeq ▸ hx)⟩
            · rintro x ⟨hxI, hxs⟩
              obtain ⟨y, hyA, hxy⟩ := exists_lt_of_lt_csSup hAne hxs
              exact ⟨hxI, (hmono hxI hyA.1 hxy.le).trans hyA.2⟩
          rw [hEq]; exact hI.inter measurableSet_Iio
      · have hEq : A = I := by
          refine Set.Subset.antisymm (fun _ hx ↦ hx.1) fun y hyI ↦ ?_
          rw [not_bddAbove_iff] at hbdd
          obtain ⟨x, hxA, hyx⟩ := hbdd y
          exact ⟨hyI, (hmono hyI hxA.1 hyx.le).trans hxA.2⟩
        rw [hEq]; exact hI
    · rw [Set.not_nonempty_iff_eq_empty.mp hAne]; exact MeasurableSet.empty
  have hC_meas : MeasurableSet {x ∈ Iᶜ | f x ≤ a} := by
    by_cases ha : 0 ≤ a
    · have hEq : {x ∈ Iᶜ | f x ≤ a} = Iᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, and_iff_left_iff_imp]
        intro hx; rw [hout x hx]; exact ha
      rw [hEq]; exact hI.compl
    · have hEq : {x ∈ Iᶜ | f x ≤ a} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hx; rw [hout x hx]; exact ha
      rw [hEq]; exact MeasurableSet.empty
  rw [hsplit]; exact hA_meas.union hC_meas

end KLMeanPinsker

section DistributionClasses

/-- Real-extended binary KL divergence lifting `InformationTheory.binaryKL` from `[0, 1]` to `ℝ`
(taking value `⊤` outside `[0, 1]`). -/
noncomputable def bernoulliKL (m q : ℝ) : ℝ≥0∞ :=
  if hm : m ∈ Set.Icc (0 : ℝ) 1 then
    if hq : q ∈ Set.Icc (0 : ℝ) 1 then
      binaryKL ⟨m, hm⟩ ⟨q, hq⟩
    else ⊤
  else ⊤

theorem bernoulliKL_def (m q : ℝ) :
    bernoulliKL m q =
      if hm : m ∈ Set.Icc (0 : ℝ) 1 then
        if hq : q ∈ Set.Icc (0 : ℝ) 1 then binaryKL ⟨m, hm⟩ ⟨q, hq⟩ else ⊤
      else ⊤ := by
  rfl

@[simp]
theorem bernoulliKL_apply {m q : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliKL m q = binaryKL ⟨m, hm⟩ ⟨q, hq⟩ := by
  simp [bernoulliKL_def, hm, hq]

theorem bernoulliKL_eq_top_of_notMem_left {m : ℝ} (hm : ¬ m ∈ Set.Icc (0 : ℝ) 1) (q : ℝ) :
    bernoulliKL m q = ⊤ := by
  simp [bernoulliKL_def, hm]

/-- Bernoulli KL satisfies the quadratic Pinsker bound on `[0, 1]` with constant `c = 2`
(`eqn-pinsker`, `main.tex:635`). -/
theorem hasKLMeanPinsker_bernoulliKL : HasKLMeanPinsker (Set.Icc (0 : ℝ) 1) bernoulliKL 2 := by
  refine ⟨by norm_num, fun m hm ↦ ?_, fun m hm q hq ↦ ?_⟩
  · simp [hm]
  · simp only [bernoulliKL_apply hm hq]
    exact ofReal_two_mul_sq_sub_le_binaryKL ⟨m, hm⟩ ⟨q, hq⟩

private noncomputable def bernoulliKLLeftFun (q p : ℝ) : ℝ :=
  p * Real.log p + (1 - p) * Real.log (1 - p) - p * Real.log q - (1 - p) * Real.log (1 - q)

private lemma binaryKL_eq_ofReal_bernoulliKLLeftFun {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    binaryKL ⟨p, hp⟩ ⟨q, hq0.le, hq1.le⟩ = ENNReal.ofReal (bernoulliKLLeftFun q p) := by
  rw [binaryKL_of_pos_of_lt_one ⟨p, hp⟩ hq0 hq1]
  congr 1
  dsimp only [bernoulliKLLeftFun]
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · simp
    · rw [Real.log_div hp0.ne' hq0.ne', Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hq1).ne']
      ring

/-- For `0 ≤ m₁ ≤ m₂ ≤ q ≤ 1`, `bernoulliKL m₂ q ≤ bernoulliKL m₁ q`. -/
theorem bernoulliKL_anti_left_of_le {m₁ m₂ q : ℝ} (hm₁0 : 0 ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (hm₂q : m₂ ≤ q) (hq1 : q ≤ 1) :
    bernoulliKL m₂ q ≤ bernoulliKL m₁ q := by
  have hm₁ : m₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hm₁0, hm₁₂.trans (hm₂q.trans hq1)⟩
  have hm₂ : m₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hm₁0.trans hm₁₂, hm₂q.trans hq1⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hm₁0.trans (hm₁₂.trans hm₂q), hq1⟩
  rw [bernoulliKL_apply hm₂ hq, bernoulliKL_apply hm₁ hq]
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · have h1 : (⟨m₁, hm₁⟩ : unitInterval) = 0 := Subtype.ext (le_antisymm (hm₁₂.trans hm₂q) hm₁0)
    have h2 : (⟨m₂, hm₂⟩ : unitInterval) = 0 := Subtype.ext (le_antisymm hm₂q (hm₁0.trans hm₁₂))
    simp [h1, h2]
  · rcases eq_or_lt_of_le hq1 with rfl | hq1'
    · rw [show (⟨1, hq⟩ : unitInterval) = 1 from rfl, binaryKL_one_right, binaryKL_one_right]
      by_cases h1 : m₁ = 1
      · subst h1
        have h2 : m₂ = 1 := le_antisymm hm₂.2 hm₁₂
        subst h2
        exact le_rfl
      · have h1u : (⟨m₁, hm₁⟩ : unitInterval) ≠ 1 := fun h ↦ h1 (congrArg Subtype.val h)
        simp [h1u]
    · rw [binaryKL_eq_ofReal_bernoulliKLLeftFun hm₂ hq0 hq1',
        binaryKL_eq_ofReal_bernoulliKLLeftFun hm₁ hq0 hq1']
      refine ENNReal.ofReal_le_ofReal ?_
      have hcont : Continuous (bernoulliKLLeftFun q) := by
        change Continuous fun p ↦ p * Real.log p + (1 - p) * Real.log (1 - p) -
          p * Real.log q - (1 - p) * Real.log (1 - q)
        fun_prop
      have hanti : AntitoneOn (bernoulliKLLeftFun q) (Set.Icc 0 q) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 q) hcont.continuousOn
          (f' := fun p ↦ Real.log p - Real.log (1 - p) - Real.log q + Real.log (1 - q))
          (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · rw [interior_Icc] at hp
          have hp1 : p < 1 := hp.2.trans hq1'
          have d1 := Real.hasDerivAt_mul_log hp.1.ne'
          have d2 := (Real.hasDerivAt_mul_log (sub_pos.mpr hp1).ne').comp p
            ((hasDerivAt_id p).const_sub 1)
          have d3 := (hasDerivAt_id p).mul_const (Real.log q)
          have d4 := ((hasDerivAt_id p).const_sub 1).mul_const (Real.log (1 - q))
          have hd : HasDerivAt (bernoulliKLLeftFun q)
              (Real.log p - Real.log (1 - p) - Real.log q + Real.log (1 - q)) p :=
            (((d1.add d2).sub d3).sub d4).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
          exact hd.hasDerivWithinAt
        · rw [interior_Icc] at hp
          have hlog1 : Real.log p ≤ Real.log q := Real.log_le_log hp.1 hp.2.le
          have hlog2 : Real.log (1 - q) ≤ Real.log (1 - p) :=
            Real.log_le_log (sub_pos.mpr hq1') (sub_le_sub_left hp.2.le 1)
          linarith
      exact hanti ⟨hm₁0, hm₁₂.trans hm₂q⟩ ⟨hm₁0.trans hm₁₂, hm₂q⟩ hm₁₂

/-- Measurability of the Bernoulli KL-UCB index `x ↦ klIndex [0, 1] bernoulliKL x r` on `ℝ` for
all `r ≥ 0`. -/
theorem measurable_klIndex_bernoulliKL {r : ℝ} (hr : 0 ≤ r) :
    Measurable fun x ↦ klIndex (Set.Icc (0 : ℝ) 1) bernoulliKL x r := by
  refine measurable_of_monotoneOn_of_outside_zero
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)) ?_ fun x hx ↦ ?_
  · refine klIndex_mono_left_of_kl_anti hasKLMeanPinsker_bernoulliKL hr ?_
    intro m₁ hm₁ m₂ hm₂ q hq hm₁₂ hm₂q
    exact bernoulliKL_anti_left_of_le hm₁.1 hm₁₂ hm₂q hq.2
  · rw [klIndex_def]
    have hempty : {q ∈ Set.Icc (0 : ℝ) 1 | bernoulliKL x q ≤ ENNReal.ofReal r} = ∅ := by
      ext q; simp [bernoulliKL_eq_top_of_notMem_left hx]
    rw [hempty, Real.sSup_empty]

/-- Any family of `[0, 1]`-supported probability measures on `ℝ` indexed by their mean `m ∈ I`
satisfies `HasKLMeanPinsker I (fun m q ↦ klDiv (P m) (P q)) 2` (`eqn-pinsker`,
`main.tex:635`). -/
theorem hasKLMeanPinsker_klDiv_Icc {I : Set ℝ} (P : ℝ → Measure ℝ)
    (hprob : ∀ m ∈ I, IsProbabilityMeasure (P m))
    (hsupp : ∀ m ∈ I, ∀ᵐ x ∂(P m), x ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ m ∈ I, ∫ x, x ∂(P m) = m) :
    HasKLMeanPinsker I (fun m q ↦ klDiv (P m) (P q)) 2 := by
  refine ⟨by norm_num, fun m hm ↦ ?_, fun m hm q hq ↦ ?_⟩
  · have := hprob m hm
    exact klDiv_self _
  · have := hprob m hm
    have := hprob q hq
    simpa only [hmean m hm, hmean q hq] using
      ofReal_two_mul_sq_integral_sub_le_klDiv (hsupp m hm) (hsupp q hq)

/-- For any family of `[0, 1]`-supported probability measures `P m` on `ℝ` with mean `m ∈ I`, the
information projection `(m, q) ↦ klInfEq (P m) q` satisfies `HasKLMeanPinsker I _ 2`. -/
theorem hasKLMeanPinsker_klInfEq_Icc {I : Set ℝ} (P : ℝ → Measure ℝ)
    (hprob : ∀ m ∈ I, IsProbabilityMeasure (P m))
    (hsupp : ∀ m ∈ I, ∀ᵐ x ∂(P m), x ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ m ∈ I, ∫ x, x ∂(P m) = m) :
    HasKLMeanPinsker I (fun m q ↦ klInfEq (P m) q) 2 := by
  refine ⟨by norm_num, fun m hm ↦ ?_, fun m hm q hq ↦ ?_⟩
  · have := hprob m hm
    exact le_antisymm
      ((klInfEq_le_klDiv (hsupp m hm) (hmean m hm)).trans_eq (klDiv_self _)) zero_le
  · have := hprob m hm
    dsimp only
    rw [klInfEq_def]
    refine le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf fun hr_supp ↦ le_iInf fun hr_mean ↦ ?_
    simpa only [hmean m hm, hr_mean] using
      ofReal_two_mul_sq_integral_sub_le_klDiv (hsupp m hm) hr_supp

/-- Any `[0, 1]`-supported probability measure `ν` with positive variance has mean `μ ∈ (0, 1)`,
satisfies `Set.Icc (μ - η) (μ + η) ⊆ Set.Icc 0 1` for `η = min μ (1 - μ) > 0`, and is
`1`-sub-Gaussian around `μ`. -/
theorem mem_Ioo_and_hasSubgaussianMGF_of_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (hσ_pos : 0 < √(variance id ν)) :
    let μ : ℝ := ∫ x, x ∂ν
    let η : ℝ := min μ (1 - μ)
    μ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < η ∧ Set.Icc (μ - η) (μ + η) ⊆ Set.Icc (0 : ℝ) 1 ∧
      HasSubgaussianMGF (fun x ↦ x - μ) 1 ν := by
  intro μ η
  have hvar_pos : 0 < variance id ν := by
    by_contra! hle
    exact absurd (Real.sqrt_eq_zero_of_nonpos hle) hσ_pos.ne'
  have hint : Integrable (fun x : ℝ ↦ x) ν := Integrable.of_mem_Icc 0 1 aemeasurable_id hsupp
  have hμ0 : 0 < μ := by
    have hnn : 0 ≤ μ := integral_nonneg_of_ae (hsupp.mono fun _ hx ↦ hx.1)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hae : (id : ℝ → ℝ) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hsupp.mono fun _ hx ↦ hx.1) hint).mp h0.symm
    have hvar0 : variance id ν = 0 := by rw [variance_congr hae, variance_zero]
    exact hvar_pos.ne' hvar0
  have hμ1 : μ < 1 := by
    have hint1 : Integrable (fun x : ℝ ↦ 1 - x) ν := (integrable_const 1).sub hint
    have h1x_nn : ∀ᵐ x ∂ν, 0 ≤ 1 - x := hsupp.mono fun _ hx ↦ sub_nonneg.mpr hx.2
    have hint_1x : ∫ x, (1 - x) ∂ν = 1 - μ := by
      rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    have hnn : 0 ≤ 1 - μ := hint_1x ▸ integral_nonneg_of_ae h1x_nn
    refine lt_of_le_of_ne (sub_nonneg.mp hnn) fun h1 ↦ ?_
    have hae : (fun x : ℝ ↦ 1 - x) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h1x_nn hint1).mp (by rw [hint_1x, h1, sub_self])
    have hae1 : (id : ℝ → ℝ) =ᵐ[ν] fun _ ↦ (1 : ℝ) := hae.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx; change x = 1; linarith
    have hvar0 : variance id ν = 0 := by
      rw [variance_congr hae1, variance_eq_integral aemeasurable_const]
      simp
    exact hvar_pos.ne' hvar0
  have hη : 0 < η := lt_min hμ0 (sub_pos.mpr hμ1)
  have hsubI : Set.Icc (μ - η) (μ + η) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left μ (1 - μ)], by linarith [hx.2, min_le_right μ (1 - μ)]⟩
  have hsg0 := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := id) aemeasurable_id hsupp
  have hc_le : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by norm_num
  have hsg1 : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν :=
    { integrable_exp_mul := hsg0.integrable_exp_mul
      mgf_le := fun t ↦ (hsg0.mgf_le t).trans (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_le (sq_nonneg t)) (by norm_num))) }
  exact ⟨⟨hμ0, hμ1⟩, hη, hsubI, hsg1⟩

/-- Mean-parameterized KL divergence for the canonical 1-parameter exponential family
`θ ↦ μ.tilted (θ * X ·)` restricted to `Θ : Set ℝ`. -/
noncomputable def expFamilyKL {α : Type*} [MeasurableSpace α] (X : α → ℝ) (μ : Measure α)
    (Θ : Set ℝ) (x y : ℝ) : ℝ≥0∞ := by
  classical
  exact if hx : ∃ θ₁ ∈ Θ, ∫ ω, X ω ∂(μ.tilted (θ₁ * X ·)) = x then
    if hy : ∃ θ₂ ∈ Θ, ∫ ω, X ω ∂(μ.tilted (θ₂ * X ·)) = y then
      klDiv (μ.tilted (hx.choose * X ·)) (μ.tilted (hy.choose * X ·))
    else ⊤
  else ⊤

theorem expFamilyKL_def {α : Type*} [MeasurableSpace α] (X : α → ℝ) (μ : Measure α)
    (Θ : Set ℝ) (x y : ℝ) :
    expFamilyKL X μ Θ x y =
      by classical
      exact if hx : ∃ θ₁ ∈ Θ, ∫ ω, X ω ∂(μ.tilted (θ₁ * X ·)) = x then
        if hy : ∃ θ₂ ∈ Θ, ∫ ω, X ω ∂(μ.tilted (θ₂ * X ·)) = y then
          klDiv (μ.tilted (hx.choose * X ·)) (μ.tilted (hy.choose * X ·))
        else ⊤
      else ⊤ := by
  rfl

private lemma tilted_mul_eq_of_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] {X : α → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (integrableExpSet X μ))
    (hθ₂ : θ₂ ∈ interior (integrableExpSet X μ))
    (hm : ∫ ω, X ω ∂(μ.tilted (θ₁ * X ·)) = ∫ ω, X ω ∂(μ.tilted (θ₂ * X ·))) :
    μ.tilted (θ₁ * X ·) = μ.tilted (θ₂ * X ·) := by
  have := isProbabilityMeasure_tilted_mul hθ₁
  have := isProbabilityMeasure_tilted_mul hθ₂
  have hsum := toReal_klDiv_add_symm_tilted_mul hθ₁ hθ₂
  rw [← integral_tilted_mul_self hθ₁, ← integral_tilted_mul_self hθ₂, hm, sub_self, mul_zero]
    at hsum
  have htoReal0 : (klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·))).toReal = 0 :=
    le_antisymm (by linarith [ENNReal.toReal_nonneg (a := klDiv (μ.tilted (θ₂ * X ·))
      (μ.tilted (θ₁ * X ·)))]) ENNReal.toReal_nonneg
  have hkl0 : klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·)) = 0 := by
    rw [← ENNReal.ofReal_toReal (klDiv_tilted_mul_ne_top hθ₁ hθ₂), htoReal0, ENNReal.ofReal_zero]
  exact klDiv_eq_zero_iff.mp hkl0

@[simp]
theorem expFamilyKL_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {X : α → ℝ} {Θ : Set ℝ} (hΘ : Θ ⊆ interior (integrableExpSet X μ)) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    expFamilyKL X μ Θ (∫ ω, X ω ∂(μ.tilted (θ₁ * X ·)))
        (∫ ω, X ω ∂(μ.tilted (θ₂ * X ·))) =
      klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·)) := by
  classical
  have hx : ∃ θ ∈ Θ, ∫ ω, X ω ∂(μ.tilted (θ * X ·)) =
      ∫ ω, X ω ∂(μ.tilted (θ₁ * X ·)) := ⟨θ₁, hθ₁, rfl⟩
  have hy : ∃ θ ∈ Θ, ∫ ω, X ω ∂(μ.tilted (θ * X ·)) =
      ∫ ω, X ω ∂(μ.tilted (θ₂ * X ·)) := ⟨θ₂, hθ₂, rfl⟩
  rw [expFamilyKL_def, dite_eq_left hx, dite_eq_left hy]
  rw [tilted_mul_eq_of_integral_eq (hΘ hx.choose_spec.1) (hΘ hθ₁) hx.choose_spec.2,
    tilted_mul_eq_of_integral_eq (hΘ hy.choose_spec.1) (hΘ hθ₂) hy.choose_spec.2]

theorem expFamilyKL_eq_top_of_notMem_left {α : Type*} [MeasurableSpace α] (X : α → ℝ)
    (μ : Measure α) (Θ : Set ℝ) {x : ℝ}
    (hx : ¬ x ∈ (fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))) '' Θ) (y : ℝ) :
    expFamilyKL X μ Θ x y = ⊤ := by
  classical
  have hne : ¬ ∃ θ ∈ Θ, ∫ ω, X ω ∂(μ.tilted (θ * X ·)) = x := fun h ↦ hx h
  rw [expFamilyKL_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

private lemma monotoneOn_integral_tilted_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : α → ℝ} {Θ : Set ℝ}
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ)) :
    MonotoneOn (fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))) Θ := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  have hsub : Set.Icc θ₁ θ₂ ⊆ Θ := hΘ_conv.ordConnected.out hθ₁ hθ₂
  have hmono : MonotoneOn (fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))) (Set.Icc θ₁ θ₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ₁ θ₂)
      (fun t ht ↦ (hasDerivAt_integral_tilted_mul_self
        (hΘ_sub (hsub ht))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_integral_tilted_mul_self
        (hΘ_sub (hsub (interior_subset ht)))).hasDerivWithinAt)
      (fun t _ ↦ variance_nonneg _ _)
  exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- Quadratic Pinsker lower bound for canonical 1-parameter exponential families under a uniform
variance bound `V_max` (`main.tex:635`). -/
theorem sq_mean_sub_le_toReal_klDiv_tilted_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] {X : α → ℝ} {Θ : Set ℝ} (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ)) {V_max : ℝ} (hV_pos : 0 < V_max)
    (hV_ub : ∀ θ ∈ Θ, variance X (μ.tilted (θ * X ·)) ≤ V_max)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    (1 / (2 * V_max)) *
        (∫ ω, X ω ∂(μ.tilted (θ₁ * X ·)) - ∫ ω, X ω ∂(μ.tilted (θ₂ * X ·))) ^ 2 ≤
      (klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·))).toReal := by
  let m : ℝ → ℝ := fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))
  let h : ℝ → ℝ := fun t ↦ cgf X μ t - cgf X μ θ₁ - (t - θ₁) * m θ₁ -
    (1 / (2 * V_max)) * (m t - m θ₁) ^ 2
  have hm_mono : MonotoneOn m Θ := monotoneOn_integral_tilted_mul hΘ_conv hΘ_sub
  have hh_deriv : ∀ t ∈ interior (integrableExpSet X μ),
      HasDerivAt h ((m t - m θ₁) * (1 - variance X (μ.tilted (t * X ·)) / V_max)) t := by
    intro t ht
    have d1 : HasDerivAt (cgf X μ) (m t) t := by
      rw [show m t = deriv (cgf X μ) t from integral_tilted_mul_self ht]
      exact (analyticOnNhd_cgf t ht).differentiableAt.hasDerivAt
    have d2 : HasDerivAt (fun s ↦ (s - θ₁) * m θ₁) (m θ₁) t := by
      simpa using ((hasDerivAt_id t).sub_const θ₁).mul_const (m θ₁)
    have d3 : HasDerivAt m (variance X (μ.tilted (t * X ·))) t :=
      hasDerivAt_integral_tilted_mul_self ht
    have d4 : HasDerivAt (fun s ↦ (1 / (2 * V_max)) * (m s - m θ₁) ^ 2)
        ((1 / (2 * V_max)) * (2 * (m t - m θ₁) ^ 1 * variance X (μ.tilted (t * X ·)))) t :=
      ((d3.sub_const (m θ₁)).pow 2).const_mul (1 / (2 * V_max))
    convert ((d1.sub_const (cgf X μ θ₁)).sub d2).sub d4 using 1
    field_simp [hV_pos.ne']
  have hh0 : h θ₁ = 0 := by simp [h]
  have hhθ₂ : h θ₂ =
      (klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·))).toReal -
        (1 / (2 * V_max)) * (m θ₁ - m θ₂) ^ 2 := by
    rw [toReal_klDiv_tilted_mul (hΘ_sub hθ₁) (hΘ_sub hθ₂), ← integral_tilted_mul_self (hΘ_sub hθ₁)]
    dsimp only [h, m]
    rw [show (m θ₂ - m θ₁) ^ 2 = (m θ₁ - m θ₂) ^ 2 by ring]
  have hnonneg : 0 ≤ h θ₂ := by
    rcases le_total θ₁ θ₂ with h12 | h21
    · have hsub : Set.Icc θ₁ θ₂ ⊆ Θ := hΘ_conv.ordConnected.out hθ₁ hθ₂
      have hmono : MonotoneOn h (Set.Icc θ₁ θ₂) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ₁ θ₂)
          (fun t ht ↦ (hh_deriv t (hΘ_sub (hsub ht))).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hh_deriv t (hΘ_sub (hsub (interior_subset ht)))).hasDerivWithinAt)
          fun t ht ↦ mul_nonneg (sub_nonneg.mpr (hm_mono hθ₁ (hsub (interior_subset ht))
            (interior_subset ht).1)) (sub_nonneg.mpr ((div_le_one hV_pos).mpr
            (hV_ub t (hsub (interior_subset ht)))))
      exact hh0 ▸ hmono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
    · have hsub : Set.Icc θ₂ θ₁ ⊆ Θ := hΘ_conv.ordConnected.out hθ₂ hθ₁
      have hanti : AntitoneOn h (Set.Icc θ₂ θ₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc θ₂ θ₁)
          (fun t ht ↦ (hh_deriv t (hΘ_sub (hsub ht))).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hh_deriv t (hΘ_sub (hsub (interior_subset ht)))).hasDerivWithinAt)
          fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm_mono
            (hsub (interior_subset ht)) hθ₁ (interior_subset ht).2))
            (sub_nonneg.mpr ((div_le_one hV_pos).mpr (hV_ub t (hsub (interior_subset ht)))))
      exact hh0 ▸ hanti ⟨le_rfl, h21⟩ ⟨h21, le_rfl⟩ h21
  linarith

/-- Canonical 1-parameter exponential families with uniformly bounded variance `V_max` on a convex
interior subset `Θ` satisfy `HasKLMeanPinsker` with constant `1 / (2 * V_max)` (`main.tex:635`).
-/
theorem hasKLMeanPinsker_expFamilyKL {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {X : α → ℝ} {Θ : Set ℝ} (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ)) {V_max : ℝ} (hV_pos : 0 < V_max)
    (hV_ub : ∀ θ ∈ Θ, variance X (μ.tilted (θ * X ·)) ≤ V_max) :
    HasKLMeanPinsker ((fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))) '' Θ)
      (expFamilyKL X μ Θ) (1 / (2 * V_max)) := by
  refine ⟨by positivity, ?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    rw [expFamilyKL_apply hΘ_sub hθ hθ, klDiv_self]
  · rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩
    rw [expFamilyKL_apply hΘ_sub hθ₁ hθ₂,
      ← ENNReal.ofReal_toReal (klDiv_tilted_mul_ne_top (hΘ_sub hθ₁) (hΘ_sub hθ₂))]
    exact ENNReal.ofReal_le_ofReal
      (sq_mean_sub_le_toReal_klDiv_tilted_mul hΘ_conv hΘ_sub hV_pos hV_ub hθ₁ hθ₂)

/-- Monotonicity of exponential-family KL divergence in the first parameter when `θ₁ ≤ θ₂ ≤ ψ`. -/
theorem klDiv_tilted_mul_anti_left {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {X : α → ℝ} {Θ : Set ℝ} (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ)) {θ₁ θ₂ ψ : ℝ}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (h12 : θ₁ ≤ θ₂) (h2ψ : θ₂ ≤ ψ)
    (hψ : ψ ∈ interior (integrableExpSet X μ)) :
    klDiv (μ.tilted (θ₂ * X ·)) (μ.tilted (ψ * X ·)) ≤
      klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (ψ * X ·)) := by
  rw [klDiv_tilted_mul (hΘ_sub hθ₂) hψ, klDiv_tilted_mul (hΘ_sub hθ₁) hψ]
  refine ENNReal.ofReal_le_ofReal ?_
  let f : ℝ → ℝ := fun t ↦ cgf X μ ψ - cgf X μ t - (ψ - t) * deriv (cgf X μ) t
  have hf_deriv : ∀ t ∈ interior (integrableExpSet X μ),
      HasDerivAt f (-(ψ - t) * variance X (μ.tilted (t * X ·))) t := by
    intro t ht
    have d1 : HasDerivAt (cgf X μ) (deriv (cgf X μ) t) t :=
      (analyticOnNhd_cgf t ht).differentiableAt.hasDerivAt
    have d2 : HasDerivAt (fun s ↦ ψ - s) (-1) t := (hasDerivAt_id t).const_sub ψ
    have d3 : HasDerivAt (deriv (cgf X μ)) (variance X (μ.tilted (t * X ·))) t := by
      have heq : deriv (cgf X μ) =ᶠ[𝓝 t] fun s ↦ ∫ ω, X ω ∂(μ.tilted (s * X ·)) := by
        filter_upwards [isOpen_interior.mem_nhds ht] with s hs
        exact (integral_tilted_mul_self hs).symm
      exact (hasDerivAt_integral_tilted_mul_self ht).congr_of_eventuallyEq heq
    have hd : HasDerivAt f
        (0 - deriv (cgf X μ) t - ((-1) * deriv (cgf X μ) t + (ψ - t) * variance X
          (μ.tilted (t * X ·)))) t :=
      ((hasDerivAt_const t (cgf X μ ψ)).sub d1).sub (d2.mul d3)
    convert hd using 1
    ring
  have hsub : Set.Icc θ₁ θ₂ ⊆ Θ := hΘ_conv.ordConnected.out hθ₁ hθ₂
  have hanti : AntitoneOn f (Set.Icc θ₁ θ₂) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc θ₁ θ₂)
      (fun t ht ↦ (hf_deriv t (hΘ_sub (hsub ht))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (hΘ_sub (hsub (interior_subset ht)))).hasDerivWithinAt)
      fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr ((interior_subset ht).2.trans h2ψ))) (variance_nonneg _ _)
  exact hanti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

/-- Measurability of the exponential-family KL-UCB index
`x ↦ klIndex (m '' Θ) (expFamilyKL ...) x r` for all `r ≥ 0`. -/
theorem measurable_klIndex_expFamilyKL {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {X : α → ℝ} {Θ : Set ℝ} (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ)) {V_max : ℝ} (hV_pos : 0 < V_max)
    (hV_ub : ∀ θ ∈ Θ, variance X (μ.tilted (θ * X ·)) ≤ V_max) {r : ℝ} (hr : 0 ≤ r) :
    Measurable fun x ↦ klIndex ((fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))) '' Θ)
      (expFamilyKL X μ Θ) x r := by
  set m : ℝ → ℝ := fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))
  have hm_cont : ContinuousOn m Θ := fun θ hθ ↦
    (hasDerivAt_integral_tilted_mul_self (hΘ_sub hθ)).continuousAt.continuousWithinAt
  have hI_meas : MeasurableSet (m '' Θ) :=
    (hΘ_conv.isPreconnected.image m hm_cont).measurableSet
  have hm_mono : MonotoneOn m Θ := monotoneOn_integral_tilted_mul hΘ_conv hΘ_sub
  have hpin := hasKLMeanPinsker_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub
  refine measurable_of_monotoneOn_of_outside_zero hI_meas ?_ fun x hx ↦ ?_
  · refine klIndex_mono_left_of_kl_anti hpin hr ?_
    rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ _ ⟨ψ, hψ, rfl⟩ hm₁₂ hm₂ψ
    rw [expFamilyKL_apply hΘ_sub hθ₂ hψ, expFamilyKL_apply hΘ_sub hθ₁ hψ]
    rcases eq_or_lt_of_le hm₁₂ with hm_eq | hm_lt
    · rw [tilted_mul_eq_of_integral_eq (hΘ_sub hθ₁) (hΘ_sub hθ₂) hm_eq]
    · have hθ₁₂ : θ₁ ≤ θ₂ := by
        by_contra! hgt
        exact hm_lt.not_ge (hm_mono hθ₂ hθ₁ hgt.le)
      rcases eq_or_lt_of_le hm₂ψ with hm2_eq | hm2_lt
      · rw [tilted_mul_eq_of_integral_eq (hΘ_sub hθ₂) (hΘ_sub hψ) hm2_eq, klDiv_self]
        exact zero_le
      · have hθ₂ψ : θ₂ ≤ ψ := by
          by_contra! hgt
          exact hm2_lt.not_ge (hm_mono hψ hθ₂ hgt.le)
        exact klDiv_tilted_mul_anti_left hΘ_conv hΘ_sub hθ₁ hθ₂ hθ₁₂ hθ₂ψ (hΘ_sub hψ)
  · rw [klIndex_def]
    have hempty : {q ∈ m '' Θ | expFamilyKL X μ Θ x q ≤ ENNReal.ofReal r} = ∅ := by
      ext q; simp [expFamilyKL_eq_top_of_notMem_left X μ Θ hx q]
    rw [hempty, Real.sSup_empty]

/-- At an interior parameter `θ₀ ∈ interior Θ` with positive variance, the mean image `m '' Θ`
contains a nontrivial closed neighborhood `[m θ₀ - η, m θ₀ + η]`. -/
theorem exists_Icc_subset_image_tilted_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : α → ℝ} {Θ : Set ℝ} (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ))
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ interior Θ) (hvar : 0 < variance X (μ.tilted (θ₀ * X ·))) :
    ∃ η > 0, Set.Icc (∫ ω, X ω ∂(μ.tilted (θ₀ * X ·)) - η)
        (∫ ω, X ω ∂(μ.tilted (θ₀ * X ·)) + η) ⊆
      (fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))) '' Θ := by
  let m : ℝ → ℝ := fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))
  have hd : HasDerivAt m (variance X (μ.tilted (θ₀ * X ·))) θ₀ :=
    hasDerivAt_integral_tilted_mul_self (hΘ_sub (interior_subset hθ₀))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ₀)
  have hpos_r : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (m (θ₀ + t) - m θ₀) := by
    simpa only [smul_eq_mul] using hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hvar)
  have hpos_l : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ * (m (θ₀ + t) - m θ₀) := by
    simpa only [smul_eq_mul] using hd.tendsto_slope_zero_left.eventually (lt_mem_nhds hvar)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp hpos_r
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.mem_nhdsWithin_iff.mp hpos_l
  let r : ℝ := min (δ / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hr_lt_δ₁ : r < δ₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
  have hr_lt_δ₂ : r < δ₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
  have hhi_slope : 0 < r⁻¹ * (m (θ₀ + r) - m θ₀) :=
    hδ₁_ball ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ₁,
      hr_pos⟩
  have hlo_slope : 0 < (-r)⁻¹ * (m (θ₀ + -r) - m θ₀) :=
    hδ₂_ball ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr_pos]
      using hr_lt_δ₂, neg_lt_zero.mpr hr_pos⟩
  have hlt_hi : m θ₀ < m (θ₀ + r) := by
    by_contra! hle
    have : r⁻¹ * (m (θ₀ + r) - m θ₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr_pos.le) (sub_nonpos.mpr hle)
    linarith
  have hlt_lo : m (θ₀ - r) < m θ₀ := by
    rw [← sub_eq_add_neg] at hlo_slope
    by_contra! hle
    have : (-r)⁻¹ * (m (θ₀ - r) - m θ₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (neg_nonpos.mpr hr_pos.le))
        (sub_nonneg.mpr hle)
    linarith
  have hIcc_sub : Set.Icc (θ₀ - r) (θ₀ + r) ⊆ Θ := by
    intro θ hθ
    refine hδ_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  have hcont : ContinuousOn m (Set.Icc (θ₀ - r) (θ₀ + r)) := fun θ hθ ↦
    (hasDerivAt_integral_tilted_mul_self (hΘ_sub (hIcc_sub hθ))).continuousAt.continuousWithinAt
  have hivt := intermediate_value_Icc (by linarith : θ₀ - r ≤ θ₀ + r) hcont
  let η : ℝ := min (m θ₀ - m (θ₀ - r)) (m (θ₀ + r) - m θ₀)
  refine ⟨η, lt_min (sub_pos.mpr hlt_lo) (sub_pos.mpr hlt_hi), ?_⟩
  intro y hy
  have hy' : y ∈ Set.Icc (m (θ₀ - r)) (m (θ₀ + r)) :=
    ⟨by linarith [hy.1, min_le_left (m θ₀ - m (θ₀ - r)) (m (θ₀ + r) - m θ₀)],
      by linarith [hy.2, min_le_right (m θ₀ - m (θ₀ - r)) (m (θ₀ + r) - m θ₀)]⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := hivt hy'
  exact ⟨θ, hIcc_sub hθ_mem, hθ_eq⟩

end DistributionClasses

section Table2Rules

/-- KL-MOSS upper confidence bound (`tabtwo:upd-rule`, `main.tex:406-407`). -/
noncomputable def ucbKLMOSS {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) : ℝ :=
  klIndex I kl (m a) (max 0 (Real.log ((T : ℝ) / (n a : ℝ))) / (n a : ℝ))

theorem ucbKLMOSS_def {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbKLMOSS I kl T a m n =
      klIndex I kl (m a) (max 0 (Real.log ((T : ℝ) / (n a : ℝ))) / (n a : ℝ)) := by rfl

/-- KL-UCB++ upper confidence bound (`tabtwo:upd-rule`, `main.tex:410-412`). -/
noncomputable def ucbKLUCBpp {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) : ℝ :=
  let x : ℝ := ((T : ℝ) / (K : ℝ)) / (n a : ℝ)
  let h : ℝ := max 0 (Real.log (x * (max 0 (Real.log x)) ^ 2 + 1))
  klIndex I kl (m a) (h / (n a : ℝ))

theorem ucbKLUCBpp_def {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbKLUCBpp I kl T a m n =
      let x : ℝ := ((T : ℝ) / (K : ℝ)) / (n a : ℝ)
      let h : ℝ := max 0 (Real.log (x * (max 0 (Real.log x)) ^ 2 + 1))
      klIndex I kl (m a) (h / (n a : ℝ)) := by rfl

/-- KL-UCB-SWITCH upper confidence bound (`tabtwo:upd-rule`, `main.tex:414-420`), switching at
`⌊(T / K)^(1/5)⌋₊` between KL-MOSS and MOSS. -/
noncomputable def ucbKLSwitch {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) : ℝ :=
  if n a ≤ ⌊((T : ℝ) / (K : ℝ)) ^ (1 / 5 : ℝ)⌋₊ then
    ucbKLMOSS I kl T a m n
  else
    m a + √(max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n a : ℝ)))) / (n a : ℝ))

theorem ucbKLSwitch_def {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbKLSwitch I kl T a m n =
      if n a ≤ ⌊((T : ℝ) / (K : ℝ)) ^ (1 / 5 : ℝ)⌋₊ then
        ucbKLMOSS I kl T a m n
      else
        m a + √(max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n a : ℝ)))) / (n a : ℝ)) := by rfl

/-- Anytime exploration function `φ(x) := log^+(x) * (1 + (log^+(x))^2)` (`main.tex:439`). -/
noncomputable def phiAnytime (x : ℝ) : ℝ :=
  max 0 (Real.log x) * (1 + (max 0 (Real.log x)) ^ 2)

theorem phiAnytime_def (x : ℝ) :
    phiAnytime x = max 0 (Real.log x) * (1 + (max 0 (Real.log x)) ^ 2) := by rfl

theorem phiAnytime_nonneg (x : ℝ) : 0 ≤ phiAnytime x := by
  rw [phiAnytime_def]; positivity

theorem phiAnytime_monoOn : MonotoneOn phiAnytime (Set.Ioi 0) := by
  intro x hx y _ hxy
  rw [phiAnytime_def, phiAnytime_def]
  have hlog : max 0 (Real.log x) ≤ max 0 (Real.log y) :=
    max_le_max le_rfl (Real.log_le_log hx hxy)
  have h1 : 1 + (max 0 (Real.log x)) ^ 2 ≤ 1 + (max 0 (Real.log y)) ^ 2 := by gcongr
  exact mul_le_mul hlog h1 (by positivity) (by positivity)

/-- Anytime-KL-UCB-SWITCH upper confidence bound (`tabtwo:upd-rule`, `main.tex:422-439`), using
total elapsed round count `t = ∑ b, n b` and switching at `⌊(t / K)^(1/5)⌋₊`. -/
noncomputable def ucbAnytimeKLSwitch {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞)
    (_T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) : ℝ :=
  let t : ℕ := ∑ b : Fin K, n b
  let r : ℝ := phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ)
  if n a ≤ ⌊((t : ℝ) / (K : ℝ)) ^ (1 / 5 : ℝ)⌋₊ then
    klIndex I kl (m a) r
  else
    m a + √((1 / 2 : ℝ) * r)

theorem ucbAnytimeKLSwitch_def {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbAnytimeKLSwitch I kl T a m n =
      let t : ℕ := ∑ b : Fin K, n b
      let r : ℝ := phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ)
      if n a ≤ ⌊((t : ℝ) / (K : ℝ)) ^ (1 / 5 : ℝ)⌋₊ then
        klIndex I kl (m a) r
      else
        m a + √((1 / 2 : ℝ) * r) := by rfl

/-- Horizon-dependent upper envelope `U^{(1)}_a` (`main.tex:1933`) generalized to arbitrary
Pinsker constant `c > 0` via coefficient `max (1 / c) (1 / 2)`. -/
noncomputable def ucbAnytimeKLSwitchUpper {K : ℕ} (c : ℝ)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) : ℝ :=
  m a + √(max (1 / c) (1 / 2) * phiAnytime ((T : ℝ) / (n a : ℝ)) / (n a : ℝ))

theorem ucbAnytimeKLSwitchUpper_def {K : ℕ} (c : ℝ)
    (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbAnytimeKLSwitchUpper c T a m n =
      m a + √(max (1 / c) (1 / 2) * phiAnytime ((T : ℝ) / (n a : ℝ)) / (n a : ℝ)) := by rfl

theorem isSymmetricUCB_ucbKLMOSS {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) :
    IsSymmetricUCB (ucbKLMOSS (K := K) I kl) := by
  rw [isSymmetricUCB_iff]; intro T σ a m n; simp [ucbKLMOSS_def]

theorem isSymmetricUCB_ucbKLUCBpp {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) :
    IsSymmetricUCB (ucbKLUCBpp (K := K) I kl) := by
  rw [isSymmetricUCB_iff]; intro T σ a m n; simp [ucbKLUCBpp_def]

theorem isSymmetricUCB_ucbKLSwitch {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) :
    IsSymmetricUCB (ucbKLSwitch (K := K) I kl) := by
  rw [isSymmetricUCB_iff]; intro T σ a m n; simp [ucbKLSwitch_def, ucbKLMOSS_def]

theorem isSymmetricUCB_ucbAnytimeKLSwitch {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) :
    IsSymmetricUCB (ucbAnytimeKLSwitch (K := K) I kl) := by
  rw [isSymmetricUCB_iff]; intro T σ a m n
  have hsum : ∑ b : Fin K, (n (σ.symm b) : ℝ) = ∑ b : Fin K, (n b : ℝ) :=
    σ.symm.sum_comp (fun b ↦ (n b : ℝ))
  simp [ucbAnytimeKLSwitch_def, hsum]

theorem isHorizonIndepUCB_ucbAnytimeKLSwitch {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) :
    IsHorizonIndepUCB (ucbAnytimeKLSwitch (K := K) I kl) := by
  rw [isHorizonIndepUCB_iff]; intro _ _ _ _ _; rfl

theorem isMeasurableUCB_ucbKLMOSS {K : ℕ} {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    (hkl_meas : ∀ r ≥ 0, Measurable fun x ↦ klIndex I kl x r) :
    IsMeasurableUCB (ucbKLMOSS (K := K) I kl) := by
  rw [isMeasurableUCB_iff]; intro T a n
  have hr : 0 ≤ max 0 (Real.log ((T : ℝ) / (n a : ℝ))) / (n a : ℝ) := by positivity
  simpa only [ucbKLMOSS_def, Function.comp_def] using (hkl_meas _ hr).comp (measurable_pi_apply a)

theorem isMeasurableUCB_ucbKLUCBpp {K : ℕ} {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    (hkl_meas : ∀ r ≥ 0, Measurable fun x ↦ klIndex I kl x r) :
    IsMeasurableUCB (ucbKLUCBpp (K := K) I kl) := by
  rw [isMeasurableUCB_iff]; intro T a n
  have hr : 0 ≤ max 0 (Real.log ((((T : ℝ) / (K : ℝ)) / (n a : ℝ)) *
      (max 0 (Real.log (((T : ℝ) / (K : ℝ)) / (n a : ℝ)))) ^ 2 + 1)) / (n a : ℝ) := by
    positivity
  simpa only [ucbKLUCBpp_def, Function.comp_def] using (hkl_meas _ hr).comp (measurable_pi_apply a)

theorem isMeasurableUCB_ucbKLSwitch {K : ℕ} {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    (hkl_meas : ∀ r ≥ 0, Measurable fun x ↦ klIndex I kl x r) :
    IsMeasurableUCB (ucbKLSwitch (K := K) I kl) := by
  rw [isMeasurableUCB_iff]; intro T a n
  by_cases hbr : n a ≤ ⌊((T : ℝ) / (K : ℝ)) ^ (1 / 5 : ℝ)⌋₊
  · have hEq : (fun m : Fin K → ℝ ↦ ucbKLSwitch I kl T a m n) =
        fun m ↦ ucbKLMOSS I kl T a m n := funext fun m ↦ by
      rw [ucbKLSwitch_def]; exact ite_eq_left hbr
    rw [hEq]
    exact (isMeasurableUCB_iff _).mp (isMeasurableUCB_ucbKLMOSS hkl_meas) T a n
  · have hEq : (fun m : Fin K → ℝ ↦ ucbKLSwitch I kl T a m n) =
        fun m ↦ m a + √(max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n a : ℝ)))) / (n a : ℝ)) :=
      funext fun m ↦ by rw [ucbKLSwitch_def]; exact ite_eq_right hbr
    rw [hEq]; exact (measurable_pi_apply a).add measurable_const

theorem isMeasurableUCB_ucbAnytimeKLSwitch {K : ℕ} {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    (hkl_meas : ∀ r ≥ 0, Measurable fun x ↦ klIndex I kl x r) :
    IsMeasurableUCB (ucbAnytimeKLSwitch (K := K) I kl) := by
  rw [isMeasurableUCB_iff]; intro T a n
  let t : ℕ := ∑ b : Fin K, n b
  let r : ℝ := phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ)
  have hr : 0 ≤ r := div_nonneg (phiAnytime_nonneg _) (Nat.cast_nonneg _)
  by_cases hbr : n a ≤ ⌊((t : ℝ) / (K : ℝ)) ^ (1 / 5 : ℝ)⌋₊
  · have hEq : (fun m : Fin K → ℝ ↦ ucbAnytimeKLSwitch I kl T a m n) =
        fun m ↦ klIndex I kl (m a) r := funext fun m ↦ by
      rw [ucbAnytimeKLSwitch_def]; exact ite_eq_left hbr
    rw [hEq]; exact (hkl_meas r hr).comp (measurable_pi_apply a)
  · have hEq : (fun m : Fin K → ℝ ↦ ucbAnytimeKLSwitch I kl T a m n) =
        fun m ↦ m a + √((1 / 2 : ℝ) * r) :=
      funext fun m ↦ by rw [ucbAnytimeKLSwitch_def]; exact ite_eq_right hbr
    rw [hEq]; exact (measurable_pi_apply a).add measurable_const

theorem isNonPulledAntitone_ucbKLMOSS {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) :
    IsNonPulledAntitone (ucbKLMOSS (K := K) I kl) := by
  rw [isNonPulledAntitone_iff]; intro T a b m m' n hba _ _ hma
  simp [ucbKLMOSS_def, hma, Function.update_of_ne hba.symm]

theorem isNonPulledAntitone_ucbKLUCBpp {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) :
    IsNonPulledAntitone (ucbKLUCBpp (K := K) I kl) := by
  rw [isNonPulledAntitone_iff]; intro T a b m m' n hba _ _ hma
  simp [ucbKLUCBpp_def, hma, Function.update_of_ne hba.symm]

theorem isNonPulledAntitone_ucbKLSwitch {K : ℕ} (I : Set ℝ) (kl : ℝ → ℝ → ℝ≥0∞) :
    IsNonPulledAntitone (ucbKLSwitch (K := K) I kl) := by
  rw [isNonPulledAntitone_iff]; intro T a b m m' n hba _ _ hma
  simp [ucbKLSwitch_def, ucbKLMOSS_def, hma, Function.update_of_ne hba.symm]

theorem isNonPulledAntitone_ucbAnytimeKLSwitchUpper {K : ℕ} (c : ℝ) :
    IsNonPulledAntitone (ucbAnytimeKLSwitchUpper (K := K) c) := by
  rw [isNonPulledAntitone_iff]; intro T a b m m' n hba _ _ hma
  simp [ucbAnytimeKLSwitchUpper_def, hma, Function.update_of_ne hba.symm]

private lemma sqrt_div_nat_eq_div_sqrt {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    √(A / (n : ℝ)) = √A / √(n : ℝ) := by
  rw [Real.sqrt_div hA]

private lemma tail_count_bounds {K T : ℕ} [NeZero K] (hT : 4 * K ^ 2 ≤ T)
    {a : Fin K} {n n₀ : Fin K → ℕ}
    (hn₀ : ∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n₀ b : ℝ) ∧
      (n₀ b : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2))
    (hle : ∀ b : Fin K, n₀ b ≤ n b) (hhi : ∑ b : Fin K, n b ≤ T) :
    0 < n a ∧ (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n a : ℝ) ∧ (n a : ℝ) ≤ (T : ℝ) ∧
      (T : ℝ) / (n a : ℝ) ≤ 4 * (K : ℝ) ^ 2 ∧
      (T : ℝ) / ((K : ℝ) * (n a : ℝ)) ≤ 4 * (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hT_ge : 4 * (K : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hT
  have hna_lb : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n a : ℝ) :=
    (hn₀ a).1.trans (Nat.cast_le.mpr (hle a))
  have hna_ge1 : (1 : ℝ) ≤ (n a : ℝ) :=
    ((one_le_div (by positivity : (0 : ℝ) < 4 * (K : ℝ) ^ 2)).mpr hT_ge).trans hna_lb
  have hna_pos : 0 < n a := by exact_mod_cast (by linarith : (0 : ℝ) < (n a : ℝ))
  have hna_rpos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr hna_pos
  have hna_le_T : (n a : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans hhi
  have hratio1 : (T : ℝ) / (n a : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
    rw [div_le_iff₀ hna_rpos]
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ) ^ 2)).mp hna_lb]
  have hratio2 : (T : ℝ) / ((K : ℝ) * (n a : ℝ)) ≤ 4 * (K : ℝ) := by
    rw [div_le_iff₀ (mul_pos hK_pos hna_rpos)]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ) ^ 2)).mp hna_lb
    calc (T : ℝ) ≤ (n a : ℝ) * (4 * (K : ℝ) ^ 2) := h1
      _ = 4 * (K : ℝ) * ((K : ℝ) * (n a : ℝ)) := by ring
  exact ⟨hna_pos, hna_lb, hna_le_T, hratio1, hratio2⟩

theorem hasTailSandwichOn_ucbKLMOSS {K : ℕ} [NeZero K] {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    {c : ℝ} (hpin : HasKLMeanPinsker I kl c) :
    HasTailSandwichOn I (ucbKLMOSS (K := K) I kl)
      0 (√(Real.log (4 * (K : ℝ) ^ 2) / c)) (4 * K ^ 2) := by
  rw [hasTailSandwichOn_iff]; intro T hT a m n n₀ hm hn₀ hle _ hhi
  obtain ⟨hna_pos, _, _, hratio1, _⟩ := tail_count_bounds hT hn₀ hle hhi
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast NeZero.pos K
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (mul_pos (by decide) (pow_pos (NeZero.pos K) 2)) hT)
  have hna_rpos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr hna_pos
  have hr_nn : 0 ≤ max 0 (Real.log ((T : ℝ) / (n a : ℝ))) / (n a : ℝ) := by positivity
  have hlog_le : max 0 (Real.log ((T : ℝ) / (n a : ℝ))) ≤ Real.log (4 * (K : ℝ) ^ 2) :=
    max_le (Real.log_nonneg (by nlinarith)) (Real.log_le_log (div_pos hT_pos hna_rpos) hratio1)
  rw [ucbKLMOSS_def]
  refine ⟨by simpa only [zero_div, add_zero] using le_klIndex_of_hasKLMeanPinsker hpin (hm a) hr_nn,
    (klIndex_le_of_hasKLMeanPinsker hpin (hm a) hr_nn).trans ?_⟩
  have hc : 0 < c := hpin.1
  have hsq_le : √((max 0 (Real.log ((T : ℝ) / (n a : ℝ))) / (n a : ℝ)) / c) ≤
      √(Real.log (4 * (K : ℝ) ^ 2) / c) / √(n a : ℝ) := by
    rw [← sqrt_div_nat_eq_div_sqrt (div_nonneg (Real.log_nonneg (by nlinarith)) hc.le) (n a)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_div, div_div, mul_comm (n a : ℝ) c]
    exact div_le_div_of_nonneg_right hlog_le (mul_pos hc hna_rpos).le
  linarith

theorem hasTailSandwichOn_ucbKLUCBpp {K : ℕ} [NeZero K] {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    {c : ℝ} (hpin : HasKLMeanPinsker I kl c) :
    HasTailSandwichOn I (ucbKLUCBpp (K := K) I kl)
      0 (√(Real.log (4 * (K : ℝ) * (Real.log (4 * (K : ℝ))) ^ 2 + 1) / c)) (4 * K ^ 2) := by
  rw [hasTailSandwichOn_iff]; intro T hT a m n n₀ hm hn₀ hle _ hhi
  obtain ⟨hna_pos, _, _, _, hratio2⟩ := tail_count_bounds hT hn₀ hle hhi
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast NeZero.pos K
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (mul_pos (by decide) (pow_pos (NeZero.pos K) 2)) hT)
  have hna_rpos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr hna_pos
  let x : ℝ := ((T : ℝ) / (K : ℝ)) / (n a : ℝ)
  let h : ℝ := max 0 (Real.log (x * (max 0 (Real.log x)) ^ 2 + 1))
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 4 * (K : ℝ) := by simpa only [x, div_div] using hratio2
  have hlogx_le : max 0 (Real.log x) ≤ Real.log (4 * (K : ℝ)) :=
    max_le (Real.log_nonneg (by linarith)) (Real.log_le_log hx_pos hx_le)
  have harg_ge1 : 1 ≤ x * (max 0 (Real.log x)) ^ 2 + 1 := by
    have : 0 ≤ x * (max 0 (Real.log x)) ^ 2 := by positivity
    linarith
  have harg_le : x * (max 0 (Real.log x)) ^ 2 + 1 ≤
      4 * (K : ℝ) * (Real.log (4 * (K : ℝ))) ^ 2 + 1 := by
    have hsq : (max 0 (Real.log x)) ^ 2 ≤ (Real.log (4 * (K : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hlogx_le 2
    nlinarith [mul_le_mul hx_le hsq (sq_nonneg _) (by positivity)]
  have hlog4K_nn : 0 ≤ Real.log (4 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hh_le : h ≤ Real.log (4 * (K : ℝ) * (Real.log (4 * (K : ℝ))) ^ 2 + 1) :=
    max_le (Real.log_nonneg (by nlinarith [sq_nonneg (Real.log (4 * (K : ℝ)))]))
      (Real.log_le_log (by linarith) harg_le)
  have hr_nn : 0 ≤ h / (n a : ℝ) := by positivity
  rw [ucbKLUCBpp_def]
  refine ⟨by simpa only [zero_div, add_zero] using le_klIndex_of_hasKLMeanPinsker hpin (hm a) hr_nn,
    (klIndex_le_of_hasKLMeanPinsker hpin (hm a) hr_nn).trans ?_⟩
  have hc : 0 < c := hpin.1
  have hlog_top_nn : 0 ≤ Real.log (4 * (K : ℝ) * (Real.log (4 * (K : ℝ))) ^ 2 + 1) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (Real.log (4 * (K : ℝ)))])
  have hsq_le : √((h / (n a : ℝ)) / c) ≤
      √(Real.log (4 * (K : ℝ) * (Real.log (4 * (K : ℝ))) ^ 2 + 1) / c) / √(n a : ℝ) := by
    rw [← sqrt_div_nat_eq_div_sqrt (div_nonneg hlog_top_nn hc.le) (n a)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_div, div_div, mul_comm (n a : ℝ) c]
    exact div_le_div_of_nonneg_right hh_le (mul_pos hc hna_rpos).le
  linarith

theorem hasTailSandwichOn_ucbKLSwitch {K : ℕ} [NeZero K] {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    {c : ℝ} (hpin : HasKLMeanPinsker I kl c) :
    HasTailSandwichOn I (ucbKLSwitch (K := K) I kl)
      0 (max (√(Real.log (4 * (K : ℝ) ^ 2) / c)) (√(Real.log (4 * (K : ℝ))))) (4 * K ^ 2) := by
  rw [hasTailSandwichOn_iff]; intro T hT a m n n₀ hm hn₀ hle hlo hhi
  rw [ucbKLSwitch_def]
  split_ifs
  · obtain ⟨hl, hu⟩ := (hasTailSandwichOn_iff _ _ _ _ _).mp (hasTailSandwichOn_ucbKLMOSS hpin)
      T hT a m n n₀ hm hn₀ hle hlo hhi
    exact ⟨hl, hu.trans (add_le_add_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) _)⟩
  · obtain ⟨hna_pos, _, _, _, hratio2⟩ := tail_count_bounds hT hn₀ hle hhi
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast NeZero.pos K
    have hT_pos : (0 : ℝ) < (T : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (mul_pos (by decide) (pow_pos (NeZero.pos K) 2)) hT)
    have hna_rpos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr hna_pos
    have hlog_le : max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n a : ℝ)))) ≤ Real.log (4 * (K : ℝ)) :=
      max_le (Real.log_nonneg (by linarith))
        (Real.log_le_log (div_pos hT_pos (mul_pos (by linarith) hna_rpos)) hratio2)
    have hsq_le : √(max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n a : ℝ)))) / (n a : ℝ)) ≤
        √(Real.log (4 * (K : ℝ))) / √(n a : ℝ) := by
      rw [← sqrt_div_nat_eq_div_sqrt (Real.log_nonneg (by linarith)) (n a)]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_le hna_rpos.le)
    refine ⟨by rw [zero_div, add_zero]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _), ?_⟩
    have hle_max : √(Real.log (4 * (K : ℝ))) / √(n a : ℝ) ≤
        max (√(Real.log (4 * (K : ℝ) ^ 2) / c)) (√(Real.log (4 * (K : ℝ)))) / √(n a : ℝ) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    linarith

theorem hasTailSandwichOn_ucbAnytimeKLSwitch {K : ℕ} [NeZero K] {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    {c : ℝ} (hpin : HasKLMeanPinsker I kl c) :
    HasTailSandwichOn I (ucbAnytimeKLSwitch (K := K) I kl)
      0 (√(max (1 / c) (1 / 2) * phiAnytime (4 * (K : ℝ)))) (4 * K ^ 2) := by
  rw [hasTailSandwichOn_iff]; intro T hT a m n n₀ hm hn₀ hle _ hhi
  obtain ⟨hna_pos, _, _, _, hratio2⟩ := tail_count_bounds hT hn₀ hle hhi
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast NeZero.pos K
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (mul_pos (by decide) (pow_pos (NeZero.pos K) 2)) hT)
  have hna_rpos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr hna_pos
  let t : ℕ := ∑ b : Fin K, n b
  have ht_pos : 0 < t := lt_of_lt_of_le hna_pos
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
  have ht_le_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast hhi
  have harg_pos : 0 < (t : ℝ) / ((K : ℝ) * (n a : ℝ)) := by positivity
  have harg_le : (t : ℝ) / ((K : ℝ) * (n a : ℝ)) ≤ 4 * (K : ℝ) :=
    (div_le_div_of_nonneg_right ht_le_T (by positivity)).trans hratio2
  have hphi_le : phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) ≤ phiAnytime (4 * (K : ℝ)) :=
    phiAnytime_monoOn harg_pos (show (0 : ℝ) < 4 * (K : ℝ) by linarith) harg_le
  let r : ℝ := phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ)
  have hr_nn : 0 ≤ r := div_nonneg (phiAnytime_nonneg _) hna_rpos.le
  let M : ℝ := max (1 / c) (1 / 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc : 0 < c := hpin.1
  rw [ucbAnytimeKLSwitch_def]
  change (if n a ≤ ⌊((t : ℝ) / (K : ℝ)) ^ (1 / 5 : ℝ)⌋₊ then
      klIndex I kl (m a) r else m a + √((1 / 2 : ℝ) * r)) ∈
    Set.Icc (m a + 0 / √(n a : ℝ)) (m a + √(M * phiAnytime (4 * (K : ℝ))) / √(n a : ℝ))
  split_ifs
  · refine ⟨by
        simpa only [zero_div, add_zero] using le_klIndex_of_hasKLMeanPinsker hpin (hm a) hr_nn,
      (klIndex_le_of_hasKLMeanPinsker hpin (hm a) hr_nn).trans ?_⟩
    have hsq : √(r / c) ≤ √(M * phiAnytime (4 * (K : ℝ))) / √(n a : ℝ) := by
      rw [← sqrt_div_nat_eq_div_sqrt (mul_nonneg hM_pos.le (phiAnytime_nonneg _)) (n a)]
      refine Real.sqrt_le_sqrt ?_
      calc r / c = (1 / c) * phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ) := by
            dsimp only [r]; ring
        _ ≤ M * phiAnytime (4 * (K : ℝ)) / (n a : ℝ) := div_le_div_of_nonneg_right
            (mul_le_mul (le_max_left _ _) hphi_le (phiAnytime_nonneg _) hM_pos.le) hna_rpos.le
    linarith
  · refine ⟨by rw [zero_div, add_zero]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _), ?_⟩
    have hsq : √((1 / 2 : ℝ) * r) ≤ √(M * phiAnytime (4 * (K : ℝ))) / √(n a : ℝ) := by
      rw [← sqrt_div_nat_eq_div_sqrt (mul_nonneg hM_pos.le (phiAnytime_nonneg _)) (n a)]
      refine Real.sqrt_le_sqrt ?_
      calc (1 / 2 : ℝ) * r =
            (1 / 2 : ℝ) * phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ) := by
            dsimp only [r]; ring
        _ ≤ M * phiAnytime (4 * (K : ℝ)) / (n a : ℝ) := div_le_div_of_nonneg_right
            (mul_le_mul (le_max_right _ _) hphi_le (phiAnytime_nonneg _) hM_pos.le) hna_rpos.le
    linarith

theorem hasTailSandwichOn_ucbAnytimeKLSwitchUpper {K : ℕ} [NeZero K] (I : Set ℝ) (c : ℝ) :
    HasTailSandwichOn I (ucbAnytimeKLSwitchUpper (K := K) c)
      0 (√(max (1 / c) (1 / 2) * phiAnytime (4 * (K : ℝ) ^ 2))) (4 * K ^ 2) := by
  rw [hasTailSandwichOn_iff]; intro T hT a m n n₀ _ hn₀ hle _ hhi
  obtain ⟨hna_pos, _, _, hratio1, _⟩ := tail_count_bounds hT hn₀ hle hhi
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (mul_pos (by decide) (pow_pos (NeZero.pos K) 2)) hT)
  have hna_rpos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr hna_pos
  have hphi_le : phiAnytime ((T : ℝ) / (n a : ℝ)) ≤ phiAnytime (4 * (K : ℝ) ^ 2) :=
    phiAnytime_monoOn (div_pos hT_pos hna_rpos)
      (mul_pos (by norm_num) (pow_pos hK_pos 2) : (0 : ℝ) < 4 * (K : ℝ) ^ 2) hratio1
  let M : ℝ := max (1 / c) (1 / 2)
  have hM_nn : 0 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  rw [ucbAnytimeKLSwitchUpper_def]
  refine ⟨by rw [zero_div, add_zero]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _), ?_⟩
  have hsq : √(M * phiAnytime ((T : ℝ) / (n a : ℝ)) / (n a : ℝ)) ≤
      √(M * phiAnytime (4 * (K : ℝ) ^ 2)) / √(n a : ℝ) := by
    rw [← sqrt_div_nat_eq_div_sqrt (mul_nonneg hM_nn (phiAnytime_nonneg _)) (n a)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hphi_le hM_nn) hna_rpos.le)
  linarith

/-- Envelope domination (`main.tex:1912-1938`): `ucbAnytimeKLSwitch I kl` is bounded above by
`ucbAnytimeKLSwitchUpper c` for `m ∈ I`, `n b ≥ T / (4K^2)`, and `∑ b, n b ≤ T`. -/
theorem ucbAnytimeKLSwitch_le_upper {K : ℕ} [NeZero K] {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞}
    {c : ℝ} (hpin : HasKLMeanPinsker I kl c) {T : ℕ} (hT : 4 * K ^ 2 ≤ T)
    (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) (hm : ∀ b : Fin K, m b ∈ I)
    (hn : ∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n b : ℝ))
    (_hlo : T / (2 * K) ≤ ∑ b : Fin K, n b) (hhi : ∑ b : Fin K, n b ≤ T) :
    ucbAnytimeKLSwitch I kl T a m n ≤ ucbAnytimeKLSwitchUpper c T a m n := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast NeZero.pos K
  have hT_ge : 4 * (K : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
  have hna_lb : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n a : ℝ) := hn a
  have hna_ge1 : (1 : ℝ) ≤ (n a : ℝ) :=
    ((one_le_div (by positivity : (0 : ℝ) < 4 * (K : ℝ) ^ 2)).mpr hT_ge).trans hna_lb
  have hna_rpos : (0 : ℝ) < (n a : ℝ) := lt_of_lt_of_le zero_lt_one hna_ge1
  let t : ℕ := ∑ b : Fin K, n b
  have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast hna_ge1)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
  have ht_le_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast hhi
  have harg_pos : 0 < (t : ℝ) / ((K : ℝ) * (n a : ℝ)) := by positivity
  have harg_le : (t : ℝ) / ((K : ℝ) * (n a : ℝ)) ≤ (T : ℝ) / (n a : ℝ) := by
    calc (t : ℝ) / ((K : ℝ) * (n a : ℝ))
        ≤ (T : ℝ) / ((K : ℝ) * (n a : ℝ)) := div_le_div_of_nonneg_right ht_le_T (by positivity)
      _ ≤ (T : ℝ) / (1 * (n a : ℝ)) := div_le_div_of_nonneg_left hT_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right hK1 hna_rpos.le)
      _ = (T : ℝ) / (n a : ℝ) := by rw [one_mul]
  have hphi_le : phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) ≤ phiAnytime ((T : ℝ) / (n a : ℝ)) :=
    phiAnytime_monoOn harg_pos (div_pos hT_pos hna_rpos) harg_le
  let r : ℝ := phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ)
  have hr_nn : 0 ≤ r := div_nonneg (phiAnytime_nonneg _) hna_rpos.le
  let M : ℝ := max (1 / c) (1 / 2)
  have hM_nn : 0 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  rw [ucbAnytimeKLSwitch_def, ucbAnytimeKLSwitchUpper_def]
  change (if n a ≤ ⌊((t : ℝ) / (K : ℝ)) ^ (1 / 5 : ℝ)⌋₊ then
      klIndex I kl (m a) r else m a + √((1 / 2 : ℝ) * r)) ≤
    m a + √(M * phiAnytime ((T : ℝ) / (n a : ℝ)) / (n a : ℝ))
  split_ifs
  · refine (klIndex_le_of_hasKLMeanPinsker hpin (hm a) hr_nn).trans ?_
    have hsq : √(r / c) ≤ √(M * phiAnytime ((T : ℝ) / (n a : ℝ)) / (n a : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      calc r / c = (1 / c) * phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ) := by
            dsimp only [r]; ring
        _ ≤ M * phiAnytime ((T : ℝ) / (n a : ℝ)) / (n a : ℝ) := div_le_div_of_nonneg_right
            (mul_le_mul (le_max_left _ _) hphi_le (phiAnytime_nonneg _) hM_nn) hna_rpos.le
    linarith
  · have hsq : √((1 / 2 : ℝ) * r) ≤ √(M * phiAnytime ((T : ℝ) / (n a : ℝ)) / (n a : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      calc (1 / 2 : ℝ) * r =
            (1 / 2 : ℝ) * phiAnytime ((t : ℝ) / ((K : ℝ) * (n a : ℝ))) / (n a : ℝ) := by
            dsimp only [r]; ring
        _ ≤ M * phiAnytime ((T : ℝ) / (n a : ℝ)) / (n a : ℝ) := div_le_div_of_nonneg_right
            (mul_le_mul (le_max_right _ _) hphi_le (phiAnytime_nonneg _) hM_nn) hna_rpos.le
    linarith

end Table2Rules

section CorollaryTable2

/-- **Instability of KL-MOSS (`cor:instab-Table-2`, `main.tex:643-646`)**: KL-MOSS cannot be
stable at both `T / (2 * K)` and `T` under `HasKLMeanPinsker I kl c` and measurable `klIndex`. -/
theorem cor_instab_KLMOSS {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c η : ℝ} (hη : 0 < η) (hI : Set.Icc (μ - η) (μ + η) ⊆ I)
    (hpin : HasKLMeanPinsker I kl c) (hkl_meas : ∀ r ≥ 0, Measurable fun x ↦ klIndex I kl x r)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbKLMOSS I kl) T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbKLMOSS I kl) T tape tie) a T ω) :=
  thm_Instability_on_interval hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep (ucbKLMOSS I kl) (isMeasurableUCB_ucbKLMOSS hkl_meas)
    (isSymmetricUCB_ucbKLMOSS I kl) (isNonPulledAntitone_ucbKLMOSS I kl) hη hI
    (hasTailSandwichOn_ucbKLMOSS hpin) hsub

/-- **Instability of KL-UCB++ (`cor:instab-Table-2`, `main.tex:643-646`)**: KL-UCB++ cannot be
stable at both `T / (2 * K)` and `T`. -/
theorem cor_instab_KLUCBpp {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c η : ℝ} (hη : 0 < η) (hI : Set.Icc (μ - η) (μ + η) ⊆ I)
    (hpin : HasKLMeanPinsker I kl c) (hkl_meas : ∀ r ≥ 0, Measurable fun x ↦ klIndex I kl x r)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbKLUCBpp I kl) T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbKLUCBpp I kl) T tape tie) a T ω) :=
  thm_Instability_on_interval hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep (ucbKLUCBpp I kl) (isMeasurableUCB_ucbKLUCBpp hkl_meas)
    (isSymmetricUCB_ucbKLUCBpp I kl) (isNonPulledAntitone_ucbKLUCBpp I kl) hη hI
    (hasTailSandwichOn_ucbKLUCBpp hpin) hsub

/-- **Instability of KL-UCB-SWITCH (`cor:instab-Table-2`, `main.tex:643-646`)**: KL-UCB-SWITCH
cannot be stable at both `T / (2 * K)` and `T`. -/
theorem cor_instab_KLSwitch {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c η : ℝ} (hη : 0 < η) (hI : Set.Icc (μ - η) (μ + η) ⊆ I)
    (hpin : HasKLMeanPinsker I kl c) (hkl_meas : ∀ r ≥ 0, Measurable fun x ↦ klIndex I kl x r)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbKLSwitch I kl) T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbKLSwitch I kl) T tape tie) a T ω) :=
  thm_Instability_on_interval hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep (ucbKLSwitch I kl) (isMeasurableUCB_ucbKLSwitch hkl_meas)
    (isSymmetricUCB_ucbKLSwitch I kl) (isNonPulledAntitone_ucbKLSwitch I kl) hη hI
    (hasTailSandwichOn_ucbKLSwitch hpin) hsub

/-- **Unconditional instability of Anytime-KL-UCB-SWITCH (`cor:instab-Table-2`,
`main.tex:643-646, 1910-1944`)**: proved unconditionally via `thm_anytime_instability`. -/
theorem cor_instab_AnytimeKLSwitch {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    {I : Set ℝ} {kl : ℝ → ℝ → ℝ≥0∞} {c η : ℝ} (hη : 0 < η) (hI : Set.Icc (μ - η) (μ + η) ⊆ I)
    (hpin : HasKLMeanPinsker I kl c) (hkl_meas : ∀ r ≥ 0, Measurable fun x ↦ klIndex I kl x r) :
    ¬ IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbAnytimeKLSwitch I kl) T tape tie) a T ω) :=
  thm_anytime_instability hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep (ucbAnytimeKLSwitch I kl) (ucbAnytimeKLSwitchUpper c)
    (isMeasurableUCB_ucbAnytimeKLSwitch hkl_meas) (isSymmetricUCB_ucbAnytimeKLSwitch I kl)
    (isHorizonIndepUCB_ucbAnytimeKLSwitch I kl) (isNonPulledAntitone_ucbAnytimeKLSwitchUpper c)
    hη hI (hasTailSandwichOn_ucbAnytimeKLSwitch hpin)
    (hasTailSandwichOn_ucbAnytimeKLSwitchUpper I c)
    fun _ hT a m n hm hn hlo hhi ↦ ucbAnytimeKLSwitch_le_upper hpin hT a m n hm hn hlo hhi

/-- Specialization of `cor_instab_KLMOSS` to any `[0, 1]`-supported reward distribution `ν` with
positive variance (`main.tex:635, 643-646`). -/
theorem cor_instab_KLMOSS_bounded01 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P (fun T a ω ↦ pullCount
      (runOptimismAct (ucbKLMOSS (Set.Icc 0 1) bernoulliKL) T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦
      pullCount (runOptimismAct (ucbKLMOSS (Set.Icc 0 1) bernoulliKL) T tape tie) a T ω) := by
  obtain ⟨_, hη, hI, hsubG⟩ := mem_Ioo_and_hasSubgaussianMGF_of_mem_Icc hsupp hσ_pos
  exact cor_instab_KLMOSS hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep hη hI hasKLMeanPinsker_bernoulliKL (fun _ hr ↦ measurable_klIndex_bernoulliKL hr)
    hsub

/-- Specialization of `cor_instab_KLUCBpp` to any `[0, 1]`-supported reward distribution `ν` with
positive variance (`main.tex:635, 643-646`). -/
theorem cor_instab_KLUCBpp_bounded01 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P (fun T a ω ↦ pullCount
      (runOptimismAct (ucbKLUCBpp (Set.Icc 0 1) bernoulliKL) T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦
      pullCount (runOptimismAct (ucbKLUCBpp (Set.Icc 0 1) bernoulliKL) T tape tie) a T ω) := by
  obtain ⟨_, hη, hI, hsubG⟩ := mem_Ioo_and_hasSubgaussianMGF_of_mem_Icc hsupp hσ_pos
  exact cor_instab_KLUCBpp hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep hη hI hasKLMeanPinsker_bernoulliKL (fun _ hr ↦ measurable_klIndex_bernoulliKL hr)
    hsub

/-- Specialization of `cor_instab_KLSwitch` to any `[0, 1]`-supported reward distribution `ν` with
positive variance (`main.tex:635, 643-646`). -/
theorem cor_instab_KLSwitch_bounded01 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P (fun T a ω ↦ pullCount
      (runOptimismAct (ucbKLSwitch (Set.Icc 0 1) bernoulliKL) T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦
      pullCount (runOptimismAct (ucbKLSwitch (Set.Icc 0 1) bernoulliKL) T tape tie) a T ω) := by
  obtain ⟨_, hη, hI, hsubG⟩ := mem_Ioo_and_hasSubgaussianMGF_of_mem_Icc hsupp hσ_pos
  exact cor_instab_KLSwitch hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep hη hI hasKLMeanPinsker_bernoulliKL (fun _ hr ↦ measurable_klIndex_bernoulliKL hr)
    hsub

/-- Unconditional specialization of `cor_instab_AnytimeKLSwitch` to any `[0, 1]`-supported reward
distribution `ν` with positive variance (`main.tex:635, 643-646, 1910-1944`). -/
theorem cor_instab_AnytimeKLSwitch_bounded01 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount
      (runOptimismAct (ucbAnytimeKLSwitch (Set.Icc 0 1) bernoulliKL) T tape tie) a T ω) := by
  obtain ⟨_, hη, hI, hsubG⟩ := mem_Ioo_and_hasSubgaussianMGF_of_mem_Icc hsupp hσ_pos
  exact cor_instab_AnytimeKLSwitch hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep hη hI hasKLMeanPinsker_bernoulliKL
    (fun _ hr ↦ measurable_klIndex_bernoulliKL hr)

private lemma expFamily_setup {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {X : α → ℝ} {Θ : Set ℝ} (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ₀))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ interior Θ) (hlaw : HasLaw X ν (μ₀.tilted (θ₀ * X ·))) :
    ∃ η > 0, Set.Icc (μ - η) (μ + η) ⊆
      (fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ := by
  have hmean_eq : ∫ ω, X ω ∂(μ₀.tilted (θ₀ * X ·)) = μ :=
    hlaw.integral_eq.trans (mean_and_memLp_of_hasSubgaussianMGF hsubG).2
  have hvar_pos : 0 < variance X (μ₀.tilted (θ₀ * X ·)) := by
    rw [hlaw.variance_eq]
    by_contra! hle
    exact absurd (Real.sqrt_eq_zero_of_nonpos hle) hσ_pos.ne'
  obtain ⟨η, hη, hI⟩ := exists_Icc_subset_image_tilted_mul hΘ_sub hθ₀ hvar_pos
  exact ⟨η, hη, hmean_eq ▸ hI⟩

/-- Specialization of `cor_instab_KLMOSS` to a `1`-sub-Gaussian member `ν` of a canonical
1-parameter exponential family at an interior parameter `θ₀ ∈ interior Θ` (`main.tex:635,
643-646`). -/
theorem cor_instab_KLMOSS_expFamily {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} [NeZero μ₀] {X : α → ℝ} {Θ : Set ℝ}
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ₀))
    {V_max : ℝ} (hV_pos : 0 < V_max) (hV_ub : ∀ θ ∈ Θ, variance X (μ₀.tilted (θ * X ·)) ≤ V_max)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ interior Θ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hlaw : HasLaw X ν (μ₀.tilted (θ₀ * X ·))) (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν)
    (hσ_pos : 0 < √(variance id ν)) {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct (ucbKLMOSS
      ((fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ) (expFamilyKL X μ₀ Θ)) T tape tie) a
      (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct (ucbKLMOSS
      ((fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ) (expFamilyKL X μ₀ Θ)) T tape tie) a
      T ω) := by
  obtain ⟨η, hη, hI⟩ := expFamily_setup hΘ_sub hsubG hσ_pos hθ₀ hlaw
  exact cor_instab_KLMOSS hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep hη hI (hasKLMeanPinsker_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub)
    (fun _ hr ↦ measurable_klIndex_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub hr) hsub

/-- Specialization of `cor_instab_KLUCBpp` to a `1`-sub-Gaussian member `ν` of a canonical
1-parameter exponential family at an interior parameter `θ₀ ∈ interior Θ` (`main.tex:635,
643-646`). -/
theorem cor_instab_KLUCBpp_expFamily {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} [NeZero μ₀] {X : α → ℝ} {Θ : Set ℝ}
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ₀))
    {V_max : ℝ} (hV_pos : 0 < V_max) (hV_ub : ∀ θ ∈ Θ, variance X (μ₀.tilted (θ * X ·)) ≤ V_max)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ interior Θ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hlaw : HasLaw X ν (μ₀.tilted (θ₀ * X ·))) (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν)
    (hσ_pos : 0 < √(variance id ν)) {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct (ucbKLUCBpp
      ((fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ) (expFamilyKL X μ₀ Θ)) T tape tie) a
      (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct (ucbKLUCBpp
      ((fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ) (expFamilyKL X μ₀ Θ)) T tape tie) a
      T ω) := by
  obtain ⟨η, hη, hI⟩ := expFamily_setup hΘ_sub hsubG hσ_pos hθ₀ hlaw
  exact cor_instab_KLUCBpp hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep hη hI (hasKLMeanPinsker_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub)
    (fun _ hr ↦ measurable_klIndex_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub hr) hsub

/-- Specialization of `cor_instab_KLSwitch` to a `1`-sub-Gaussian member `ν` of a canonical
1-parameter exponential family at an interior parameter `θ₀ ∈ interior Θ` (`main.tex:635,
643-646`). -/
theorem cor_instab_KLSwitch_expFamily {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} [NeZero μ₀] {X : α → ℝ} {Θ : Set ℝ}
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ₀))
    {V_max : ℝ} (hV_pos : 0 < V_max) (hV_ub : ∀ θ ∈ Θ, variance X (μ₀.tilted (θ * X ·)) ≤ V_max)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ interior Θ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hlaw : HasLaw X ν (μ₀.tilted (θ₀ * X ·))) (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν)
    (hσ_pos : 0 < √(variance id ν)) {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct (ucbKLSwitch
      ((fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ) (expFamilyKL X μ₀ Θ)) T tape tie) a
      (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct (ucbKLSwitch
      ((fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ) (expFamilyKL X μ₀ Θ)) T tape tie) a
      T ω) := by
  obtain ⟨η, hη, hI⟩ := expFamily_setup hΘ_sub hsubG hσ_pos hθ₀ hlaw
  exact cor_instab_KLSwitch hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep hη hI (hasKLMeanPinsker_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub)
    (fun _ hr ↦ measurable_klIndex_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub hr) hsub

/-- Unconditional specialization of `cor_instab_AnytimeKLSwitch` to a `1`-sub-Gaussian member `ν`
of a canonical 1-parameter exponential family at an interior parameter `θ₀ ∈ interior Θ`
(`main.tex:635, 643-646, 1910-1944`). -/
theorem cor_instab_AnytimeKLSwitch_expFamily {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} [NeZero μ₀] {X : α → ℝ} {Θ : Set ℝ}
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ interior (integrableExpSet X μ₀))
    {V_max : ℝ} (hV_pos : 0 < V_max) (hV_ub : ∀ θ ∈ Θ, variance X (μ₀.tilted (θ * X ·)) ≤ V_max)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ interior Θ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hlaw : HasLaw X ν (μ₀.tilted (θ₀ * X ·))) (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν)
    (hσ_pos : 0 < √(variance id ν)) {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P) (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct (ucbAnytimeKLSwitch
      ((fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ) (expFamilyKL X μ₀ Θ)) T tape tie) a
      T ω) := by
  obtain ⟨η, hη, hI⟩ := expFamily_setup hΘ_sub hsubG hσ_pos hθ₀ hlaw
  exact cor_instab_AnytimeKLSwitch hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep hη hI (hasKLMeanPinsker_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub)
    (fun _ hr ↦ measurable_klIndex_expFamilyKL hΘ_conv hΘ_sub hV_pos hV_ub hr)

end CorollaryTable2

end Papers.arxiv_2511_18750
