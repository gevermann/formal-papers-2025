module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Balancing
   Client Participation in Federated Learning Using AoI", arXiv:2505.05099 (v1),
   https://arxiv.org/abs/2505.05099. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2505_05099.AoIMarkovChain
public import Papers.arxiv_2505_05099.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Steady-State Aggregation Weight Variance for Age-Based Markov Selection

Exact mean, second-moment, and total weight variance formulas for uniform client aggregation
weights `markovPolicyWeight` under independent steady-state Bernoulli selection induced by
age-based Markov policies, together with counterexamples to the unadjusted closed-form formula,
proved under standard Lean axioms for arXiv:2505.05099v1 (*Balancing Client Participation in
Federated Learning Using AoI*, Alireza Javani and Zhiying Wang).

## Main declarations

- `Papers.arxiv_2505_05099.th5PaperFormula`: unadjusted binomial inverse-cardinality expression
  `∑_{s=1}^n (1/s) choose(n, s) p_avg^s (1 - p_avg)^(n - s) - 1/n`.
- `Papers.arxiv_2505_05099.aoiAvgSelectionUnitProb`: `unitInterval` bundling for the
  steady-state selection probability `aoiAvgSelectionProb m' p π = ∑_a π_a p_a`.
- `Papers.arxiv_2505_05099.bernoulliSelectMeasure`,
  `Papers.arxiv_2505_05099.selectedFinset`,
  `Papers.arxiv_2505_05099.forcedSelectMeasure`,
  `Papers.arxiv_2505_05099.forcedMarkovPolicyWeight`,
  `Papers.arxiv_2505_05099.nonemptySelectEvent`,
  `Papers.arxiv_2505_05099.condNonemptySelectMeasure`: product Bernoulli selection law and the
  three empty-subset conventions (zero-on-empty, forced uniform client selection, and conditioning
  on nonempty selection).
- `Papers.arxiv_2505_05099.th5_zero_on_empty_variance`,
  `Papers.arxiv_2505_05099.th5_forced_selection_variance`,
  `Papers.arxiv_2505_05099.th5_conditioned_pos_variance`,
  `Papers.arxiv_2505_05099.th5_eq_paper_at_one`: exact total weight variance under each
  convention and agreement with `th5PaperFormula` at `p_avg = 1`.
- `Papers.arxiv_2505_05099.th5_aoi_zero_on_empty_variance`,
  `Papers.arxiv_2505_05099.th5_aoi_forced_selection_variance`,
  `Papers.arxiv_2505_05099.th5_aoi_conditioned_pos_variance`: steady-state AoI Markov bridges
  specializing each exact variance formula to `aoiAvgSelectionProb m' p π`.
- `Papers.arxiv_2505_05099.th5_paper_formula_neg_counterexample`,
  `Papers.arxiv_2505_05099.th5_forced_selection_mismatch`,
  `Papers.arxiv_2505_05099.th5_all_conventions_mismatch`: concrete Markov-chain counterexamples
  showing negativity (`-63 / 200 < 0` at `n = 2`, `p_avg = 1 / 10`) and simultaneous mismatch of
  all three empty-subset conventions (`11 / 32`, `3 / 8`, and `1 / 3` versus `1 / 8` at `n = 2`,
  `p_avg = 1 / 2`).

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- Age-based Markov client selection (`\label{policy:markov}` at `main.tex:227-236`).
- Uniform selected-client weights (`\label{eq:weight-markov}` at `main.tex:811-817`), steady-state
  selection probability (`main.tex:818-824`), and variance claim (`\label{th5}`,
  `\label{eq:markov-var-result}` at `main.tex:808-838`, proof at `1702-1813`).

## Formalization Notes

In `\label{th5}` (`main.tex:808-838`, proof at `1702-1813`), the
source models `|S| ~ Binomial(n, p_avg)` under independent steady-state selection while also
assuming `|S| > 0` (`main.tex:809`) or forced uniform fallback selection on `S = ∅`
(`main.tex:1708`), yet combines the unconditioned binomial sum with `E[ω_i] = 1 / n`. Whenever
`p_avg < 1`, `P(S = ∅) = (1 - p_avg)^n > 0`:
- Zero-on-empty (`ω_i = 0` on `S = ∅`) yields subtracted term `(1 - (1 - p_avg)^n)^2 / n`
  (`th5_zero_on_empty_variance`, evaluating to `11 / 32` at `n = 2`, `p_avg = 1 / 2`).
- Forced uniform single-client selection on `S = ∅` adds `(1 - p_avg)^n` to the second moment
  (`th5_forced_selection_variance`, evaluating to `3 / 8` at `n = 2`, `p_avg = 1 / 2`).
- Conditioning `Binomial(n, p_avg)` on `|S| > 0` rescales the inverse-cardinality sum by
  `(1 - (1 - p_avg)^n)⁻¹` (`th5_conditioned_pos_variance`, evaluating to `1 / 3` at `n = 2`,
  `p_avg = 1 / 2`).
- At `n = 2`, `p_avg = 1 / 10`, `th5PaperFormula 2 (1 / 10) = -63 / 200 < 0`
  (`th5_paper_formula_neg_counterexample`), violating nonnegativity of variance.
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Steady-State Selection Probability Bounds and Carrier Bundling -/

section SteadyStateProb

/-- Nonnegativity of `aoiAvgSelectionProb m' p π` when `p` and `π` are pointwise nonnegative. -/
theorem aoiAvgSelectionProb_nonneg {m' : ℕ} {p π : Fin (m' + 1) → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hπ : ∀ a, 0 ≤ π a) :
    0 ≤ aoiAvgSelectionProb m' p π := by
  rw [aoiAvgSelectionProb_def]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ a) (hp a)

/-- Upper bound `aoiAvgSelectionProb m' p π ≤ 1` when `p a ≤ 1` for all `a` and `IsProbDist π`. -/
theorem aoiAvgSelectionProb_le_one {m' : ℕ} {p π : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ≤ 1) (hπ : IsProbDist π) :
    aoiAvgSelectionProb m' p π ≤ 1 := by
  rw [aoiAvgSelectionProb_def]
  calc
    ∑ a : Fin (m' + 1), π a * p a
      ≤ ∑ a : Fin (m' + 1), π a * 1 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hp a) (hπ.nonneg a)
    _ = ∑ a : Fin (m' + 1), π a := by simp
    _ = 1 := hπ.sum_eq_one

/-- Strict positivity of `aoiAvgSelectionProb m' p π` when `IsProbDist π` and every age state has
strictly positive selection probability `0 < p a`. -/
theorem aoiAvgSelectionProb_pos_of_forall_pos {m' : ℕ} {p π : Fin (m' + 1) → ℝ}
    (hp : ∀ a, 0 < p a) (hπ : IsProbDist π) :
    0 < aoiAvgSelectionProb m' p π := by
  obtain ⟨a₀, ha₀⟩ := hπ.exists_pos
  rw [aoiAvgSelectionProb_def]
  exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hπ.nonneg a) (hp a).le)
    ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (hp a₀)⟩

/-- Steady-state client selection probability `aoiAvgSelectionProb m' p π` bundled as an element
of `unitInterval`. -/
noncomputable def aoiAvgSelectionUnitProb {m' : ℕ} {p π : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hπ : IsProbDist π) : unitInterval :=
  ⟨aoiAvgSelectionProb m' p π, aoiAvgSelectionProb_mem_Icc hp hπ⟩

/-- Definitional equality for `aoiAvgSelectionUnitProb`. -/
theorem aoiAvgSelectionUnitProb_def {m' : ℕ} {p π : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hπ : IsProbDist π) :
    aoiAvgSelectionUnitProb hp hπ =
      ⟨aoiAvgSelectionProb m' p π, aoiAvgSelectionProb_mem_Icc hp hπ⟩ := by rfl

@[simp]
theorem coe_aoiAvgSelectionUnitProb {m' : ℕ} {p π : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hπ : IsProbDist π) :
    (aoiAvgSelectionUnitProb hp hπ : ℝ) = aoiAvgSelectionProb m' p π := by rfl

end SteadyStateProb

/-! ### Independent Bernoulli Client Selection and Empty-Subset Conventions -/

section MarkovPolicy

/-- Unadjusted closed-form binomial expression
`∑_{s=1}^n (1/s) choose(n, s) p_avg^s (1 - p_avg)^(n - s) - 1/n`. -/
noncomputable def th5PaperFormula (n : ℕ) (pAvg : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 n,
    (1 / (s : ℝ)) * (Nat.choose n s : ℝ) * pAvg ^ s * (1 - pAvg) ^ (n - s) - 1 / (n : ℝ)

/-- Definitional equality for `th5PaperFormula`. -/
theorem th5PaperFormula_def (n : ℕ) (pAvg : ℝ) :
    th5PaperFormula n pAvg =
      ∑ s ∈ Finset.Icc 1 n,
        (1 / (s : ℝ)) * (Nat.choose n s : ℝ) * pAvg ^ s * (1 - pAvg) ^ (n - s) -
          1 / (n : ℝ) := by rfl

/-- Product probability measure on `Fin n → Bool` under which each client is independently
selected with probability `pAvg`. -/
noncomputable def bernoulliSelectMeasure (n : ℕ) (pAvg : unitInterval) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false pAvg

/-- Definitional equality for `bernoulliSelectMeasure`. -/
theorem bernoulliSelectMeasure_def (n : ℕ) (pAvg : unitInterval) :
    bernoulliSelectMeasure n pAvg =
      Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false pAvg := by rfl

/-- `bernoulliSelectMeasure n pAvg` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliSelectMeasure (n : ℕ) (pAvg : unitInterval) :
    IsProbabilityMeasure (bernoulliSelectMeasure n pAvg) := by
  rw [bernoulliSelectMeasure_def]; infer_instance

/-- Selected client subset `{i : Fin n | ω i = true}` determined by a Boolean selection vector
`ω : Fin n → Bool`. -/
def selectedFinset {n : ℕ} (ω : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ ω i)

/-- Definitional equality for `selectedFinset`. -/
theorem selectedFinset_def {n : ℕ} (ω : Fin n → Bool) :
    selectedFinset ω = Finset.univ.filter (fun i : Fin n ↦ ω i) := by rfl

/-- Membership characterization for `selectedFinset`. -/
@[simp]
theorem mem_selectedFinset {n : ℕ} {ω : Fin n → Bool} {i : Fin n} :
    i ∈ selectedFinset ω ↔ ω i = true := by simp [selectedFinset]

/-- Whenever client `i` belongs to `S`, both the selected subset cardinality `(S.card : ℝ)` and
`markovPolicyWeight S i` are strictly positive. -/
theorem markovPolicyWeight_pos_of_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    0 < (S.card : ℝ) ∧ 0 < markovPolicyWeight S i := by
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  rw [markovPolicyWeight_of_mem hi]
  exact ⟨hcard, one_div_pos.mpr hcard⟩

/-- Product measure `(bernoulliSelectMeasure n pAvg).prod (Measure.uniformOfFinset Finset.univ)`
on `(Fin n → Bool) × Fin n` coupling independent Bernoulli selection with a uniform fallback
client used when no client is initially selected. -/
noncomputable def forcedSelectMeasure (n : ℕ) (pAvg : unitInterval) :
    Measure ((Fin n → Bool) × Fin n) :=
  (bernoulliSelectMeasure n pAvg).prod (Measure.uniformOfFinset Finset.univ)

/-- Definitional equality for `forcedSelectMeasure`. -/
theorem forcedSelectMeasure_def (n : ℕ) (pAvg : unitInterval) :
    forcedSelectMeasure n pAvg =
      (bernoulliSelectMeasure n pAvg).prod (Measure.uniformOfFinset Finset.univ) := by rfl

/-- When `0 < n`, `forcedSelectMeasure n pAvg` is a probability measure. -/
theorem isProbabilityMeasure_forcedSelectMeasure {n : ℕ} (hn : 0 < n) (pAvg : unitInterval) :
    IsProbabilityMeasure (forcedSelectMeasure n pAvg) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := isProbabilityMeasure_bernoulliSelectMeasure n pAvg
  let _ : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    isProbabilityMeasure_uniformOfFinset_univ
  rw [forcedSelectMeasure_def]; infer_instance

/-- Client aggregation weight under forced fallback selection: uses `selectedFinset p.1` when
nonempty, and the singleton `{p.2}` otherwise. -/
noncomputable def forcedMarkovPolicyWeight {n : ℕ} (i : Fin n)
    (p : (Fin n → Bool) × Fin n) : ℝ :=
  markovPolicyWeight (if (selectedFinset p.1).Nonempty then selectedFinset p.1 else {p.2}) i

/-- Definitional equality for `forcedMarkovPolicyWeight`. -/
theorem forcedMarkovPolicyWeight_def {n : ℕ} (i : Fin n) (p : (Fin n → Bool) × Fin n) :
    forcedMarkovPolicyWeight i p =
      markovPolicyWeight
        (if (selectedFinset p.1).Nonempty then selectedFinset p.1 else {p.2}) i := by rfl

/-- Event `{ω : Fin n → Bool | (selectedFinset ω).Nonempty}` that at least one client is
selected. -/
def nonemptySelectEvent (n : ℕ) : Set (Fin n → Bool) :=
  {ω | (selectedFinset ω).Nonempty}

/-- Definitional equality for `nonemptySelectEvent`. -/
theorem nonemptySelectEvent_def (n : ℕ) :
    nonemptySelectEvent n = {ω | (selectedFinset ω).Nonempty} := by rfl

@[simp]
theorem mem_nonemptySelectEvent {n : ℕ} {ω : Fin n → Bool} :
    ω ∈ nonemptySelectEvent n ↔ (selectedFinset ω).Nonempty := Iff.rfl

/-- Conditional selection measure `ProbabilityTheory.cond (bernoulliSelectMeasure n pAvg)
(nonemptySelectEvent n)` given that at least one client is selected. -/
noncomputable def condNonemptySelectMeasure (n : ℕ) (pAvg : unitInterval) :
    Measure (Fin n → Bool) :=
  ProbabilityTheory.cond (bernoulliSelectMeasure n pAvg) (nonemptySelectEvent n)

/-- Definitional equality for `condNonemptySelectMeasure`. -/
theorem condNonemptySelectMeasure_def (n : ℕ) (pAvg : unitInterval) :
    condNonemptySelectMeasure n pAvg =
      ProbabilityTheory.cond (bernoulliSelectMeasure n pAvg) (nonemptySelectEvent n) := by rfl

private lemma card_selectedFinset_eq_sum {n : ℕ} (ω : Fin n → Bool) :
    (selectedFinset ω).card = ∑ i : Fin n, if ω i then 1 else 0 := by
  simp [selectedFinset, Finset.sum_boole]

/-- Under `bernoulliSelectMeasure n pAvg`, the number of selected clients
`(selectedFinset ω).card` has law `Binomial(n, pAvg)`. -/
theorem hasLaw_card_selectedFinset (n : ℕ) (pAvg : unitInterval) :
    HasLaw (fun ω : Fin n → Bool ↦ (selectedFinset ω).card)
      (ProbabilityTheory.binomial n pAvg) (bernoulliSelectMeasure n pAvg) := by
  let ind : Fin n → (Fin n → Bool) → ℕ := fun i ω ↦ if ω i then 1 else 0
  have hcard :
      (fun ω : Fin n → Bool ↦ (selectedFinset ω).card) = fun ω ↦ ∑ i : Fin n, ind i ω := by
    ext ω
    exact card_selectedFinset_eq_sum ω
  have hind_law : ∀ i : Fin n,
      HasLaw (ind i) (bernoulliMeasure (1 : ℕ) 0 pAvg) (bernoulliSelectMeasure n pAvg) := by
    intro i
    have heval : HasLaw (fun ω : Fin n → Bool ↦ ω i)
        (bernoulliMeasure true false pAvg) (bernoulliSelectMeasure n pAvg) :=
      (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false pAvg) i).hasLaw
    have hmap : HasLaw (fun b : Bool ↦ if b then (1 : ℕ) else 0)
        (bernoulliMeasure (1 : ℕ) 0 pAvg) (bernoulliMeasure true false pAvg) :=
      ⟨Measurable.of_discrete.aemeasurable, by simp [map_bernoulliMeasure]⟩
    simpa [ind, Function.comp_def] using hmap.comp heval
  have hindep : iIndepFun ind (bernoulliSelectMeasure n pAvg) := by
    rw [bernoulliSelectMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin n ↦ bernoulliMeasure true false pAvg)
      (X := fun _ (b : Bool) ↦ if b then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [hcard]
  simpa only [Fintype.card_fin] using iIndepFun.hasLaw_sum_bernoulli hindep hind_law

private lemma integral_inv_card_selectedFinset (n : ℕ) (pAvg : unitInterval) :
    ∫ ω : Fin n → Bool, (1 / ((selectedFinset ω).card : ℝ)) ∂bernoulliSelectMeasure n pAvg =
      ∑ s ∈ Finset.Icc 1 n,
        (1 / (s : ℝ)) * (Nat.choose n s : ℝ) * (pAvg : ℝ) ^ s * (1 - (pAvg : ℝ)) ^ (n - s) := by
  have hlaw := hasLaw_card_selectedFinset n pAvg
  rw [← integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    (f := fun s : ℕ ↦ 1 / (s : ℝ)),
    hlaw.map_eq, integral_binomial]
  have hIic : (Finset.Iic n).erase 0 = Finset.Icc 1 n := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_Iic, Finset.mem_Icc]
    omega
  rw [← Finset.add_sum_erase (Finset.Iic n) _ (Finset.mem_Iic.mpr (Nat.zero_le n)), hIic]
  simp only [Nat.cast_zero, div_zero, smul_eq_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma integral_indicator_nonempty_selectedFinset (n : ℕ) (pAvg : unitInterval) :
    ∫ ω : Fin n → Bool, (if (selectedFinset ω).Nonempty then (1 : ℝ) else 0)
        ∂bernoulliSelectMeasure n pAvg =
      1 - (1 - (pAvg : ℝ)) ^ n := by
  have hlaw := hasLaw_card_selectedFinset n pAvg
  have hfun_eq :
      (fun ω : Fin n → Bool ↦ if (selectedFinset ω).Nonempty then (1 : ℝ) else 0) =
        fun ω ↦ (fun s : ℕ ↦ if s = 0 then (0 : ℝ) else 1) ((selectedFinset ω).card) := by
    ext ω
    by_cases hne : (selectedFinset ω).Nonempty
    · simp [hne, Finset.card_ne_zero.mpr hne]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  rw [hfun_eq,
    ← integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable
      (f := fun s : ℕ ↦ if s = 0 then (0 : ℝ) else 1),
    hlaw.map_eq, integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
  simp only [↓reduceIte, smul_eq_mul, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, mul_one]
  have htot := add_pow (pAvg : ℝ) (1 - (pAvg : ℝ)) n
  have hadd : (pAvg : ℝ) + (1 - (pAvg : ℝ)) = 1 := by ring
  rw [hadd, one_pow, Finset.sum_range_succ'] at htot
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at htot
  have halign :
      ∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : ℝ) * (pAvg : ℝ) ^ (k + 1) *
            (1 - (pAvg : ℝ)) ^ (n - (k + 1)) =
        ∑ k ∈ Finset.range n,
          (pAvg : ℝ) ^ (k + 1) * (1 - (pAvg : ℝ)) ^ (n - (k + 1)) *
            (Nat.choose n (k + 1) : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [halign]
  linarith

/-- Real probability `1 - (1 - pAvg)^n` of selecting a nonempty subset of clients under
`bernoulliSelectMeasure n pAvg`. -/
theorem bernoulliSelectMeasure_real_nonempty (n : ℕ) (pAvg : unitInterval) :
    (bernoulliSelectMeasure n pAvg).real (nonemptySelectEvent n) =
      1 - (1 - (pAvg : ℝ)) ^ n := by
  have hmeas : MeasurableSet (nonemptySelectEvent n) := MeasurableSet.of_discrete
  rw [← integral_indicator_one hmeas, ← integral_indicator_nonempty_selectedFinset]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hne : (selectedFinset ω).Nonempty <;> simp [Set.indicator, hne]

/-- Strict positivity `0 < 1 - (1 - pAvg)^n` of the nonempty-selection probability when `0 < n`
and `0 < (pAvg : ℝ)`. -/
theorem one_sub_one_sub_pow_pos {n : ℕ} (hn : 0 < n) {pAvg : unitInterval}
    (hp : 0 < (pAvg : ℝ)) :
    0 < 1 - (1 - (pAvg : ℝ)) ^ n := by
  have hlt1 : 1 - (pAvg : ℝ) < 1 := by linarith
  have hnonneg : 0 ≤ 1 - (pAvg : ℝ) := unitInterval.one_sub_nonneg pAvg
  have hpow_lt : (1 - (pAvg : ℝ)) ^ n < 1 := pow_lt_one₀ hnonneg hlt1 hn.ne'
  linarith

/-- When `0 < n` and `0 < (pAvg : ℝ)`, `condNonemptySelectMeasure n pAvg` is a probability
measure. -/
theorem isProbabilityMeasure_condNonemptySelectMeasure {n : ℕ} (hn : 0 < n)
    {pAvg : unitInterval} (hp : 0 < (pAvg : ℝ)) :
    IsProbabilityMeasure (condNonemptySelectMeasure n pAvg) := by
  let _ := isProbabilityMeasure_bernoulliSelectMeasure n pAvg
  have hden_ne : 1 - (1 - (pAvg : ℝ)) ^ n ≠ 0 := (one_sub_one_sub_pow_pos hn hp).ne'
  have hreal_ev := bernoulliSelectMeasure_real_nonempty n pAvg
  have hne_ev : bernoulliSelectMeasure n pAvg (nonemptySelectEvent n) ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal_ev
    exact hden_ne hreal_ev.symm
  rw [condNonemptySelectMeasure_def]
  exact cond_isProbabilityMeasure hne_ev

private lemma bernoulliSelectMeasure_swap_mp {n : ℕ} (pAvg : unitInterval) (i j : Fin n) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) (Equiv.swap i j))
      (bernoulliSelectMeasure n pAvg) (bernoulliSelectMeasure n pAvg) := by
  rw [bernoulliSelectMeasure_def]
  exact measurePreserving_piCongrLeft (fun _ : Fin n ↦ bernoulliMeasure true false pAvg)
    (Equiv.swap i j)

private lemma piCongrLeft_swap_apply {n : ℕ} (i j : Fin n) (ω : Fin n → Bool) (k : Fin n) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) (Equiv.swap i j) ω) k =
      ω (Equiv.swap i j k) := by
  change (Equiv.piCongrLeft (fun _ : Fin n ↦ Bool) (Equiv.swap i j) ω) k = ω (Equiv.swap i j k)
  conv_lhs => rw [← Equiv.swap_apply_self i j k]
  exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Bool) (Equiv.swap i j) ω (Equiv.swap i j k)

private lemma integral_markovPolicyWeight_symm {n : ℕ} (pAvg : unitInterval) (i j : Fin n) :
    ∫ ω : Fin n → Bool, markovPolicyWeight (selectedFinset ω) i ∂bernoulliSelectMeasure n pAvg =
      ∫ ω : Fin n → Bool,
        markovPolicyWeight (selectedFinset ω) j ∂bernoulliSelectMeasure n pAvg := by
  have hmp := bernoulliSelectMeasure_swap_mp pAvg i j
  rw [← hmp.integral_comp' (g := fun ω ↦ markovPolicyWeight (selectedFinset ω) j)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have hcard :
      (selectedFinset
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) (Equiv.swap i j) ω)).card =
        (selectedFinset ω).card := by
    rw [card_selectedFinset_eq_sum, card_selectedFinset_eq_sum]
    simp_rw [piCongrLeft_swap_apply]
    exact Equiv.sum_comp (Equiv.swap i j) (fun k : Fin n ↦ if ω k then 1 else 0)
  by_cases hi : ω i = true
  · have hj :
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) (Equiv.swap i j) ω) j = true := by
      rw [piCongrLeft_swap_apply, Equiv.swap_apply_right, hi]
    have hmem_i : i ∈ selectedFinset ω := mem_selectedFinset.mpr hi
    have hmem_j :
        j ∈ selectedFinset
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) (Equiv.swap i j) ω) :=
      mem_selectedFinset.mpr hj
    rw [markovPolicyWeight_of_mem hmem_i, markovPolicyWeight_of_mem hmem_j, hcard]
  · have hj :
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) (Equiv.swap i j) ω) j ≠ true := by
      rw [piCongrLeft_swap_apply, Equiv.swap_apply_right]
      exact hi
    have hnot_i : i ∉ selectedFinset ω := by simp [hi]
    have hnot_j :
        j ∉ selectedFinset
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) (Equiv.swap i j) ω) := by
      simp [hj]
    rw [markovPolicyWeight_of_notMem hnot_i, markovPolicyWeight_of_notMem hnot_j]

private lemma sum_markovPolicyWeight_eq_indicator {n : ℕ} (ω : Fin n → Bool) :
    ∑ i : Fin n, markovPolicyWeight (selectedFinset ω) i =
      if (selectedFinset ω).Nonempty then 1 else 0 := by
  by_cases hne : (selectedFinset ω).Nonempty
  · have hpos : ((selectedFinset ω).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
    calc
      ∑ i : Fin n, markovPolicyWeight (selectedFinset ω) i
        = ∑ i ∈ selectedFinset ω, markovPolicyWeight (selectedFinset ω) i := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
            exact markovPolicyWeight_of_notMem hi
      _ = ∑ _i ∈ selectedFinset ω, (1 : ℝ) / (selectedFinset ω).card := by
            refine Finset.sum_congr rfl fun i hi ↦ markovPolicyWeight_of_mem hi
      _ = 1 := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_one_div_cancel hpos
      _ = if (selectedFinset ω).Nonempty then 1 else 0 := by simp [hne]
  · have hemp : selectedFinset ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hemp, Finset.not_nonempty_empty, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ markovPolicyWeight_of_notMem (Finset.notMem_empty i)

private lemma sum_markovPolicyWeight_sq_eq_inv_card {n : ℕ} (ω : Fin n → Bool) :
    ∑ i : Fin n, (markovPolicyWeight (selectedFinset ω) i) ^ 2 =
      1 / ((selectedFinset ω).card : ℝ) := by
  by_cases hne : (selectedFinset ω).Nonempty
  · have hpos : ((selectedFinset ω).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
    calc
      ∑ i : Fin n, (markovPolicyWeight (selectedFinset ω) i) ^ 2
        = ∑ i ∈ selectedFinset ω, (markovPolicyWeight (selectedFinset ω) i) ^ 2 := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
            rw [markovPolicyWeight_of_notMem hi, sq, zero_mul]
      _ = ∑ _i ∈ selectedFinset ω, ((1 : ℝ) / (selectedFinset ω).card) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi ↦ by rw [markovPolicyWeight_of_mem hi]
      _ = 1 / ((selectedFinset ω).card : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            field_simp [hpos]
  · have hemp : selectedFinset ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hemp, Finset.card_empty, Nat.cast_zero, div_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [markovPolicyWeight_of_notMem (Finset.notMem_empty i), sq, zero_mul]

/-- Expected client weight `(1 - (1 - pAvg)^n) / n` under `bernoulliSelectMeasure n pAvg` with
the zero-on-empty convention. -/
theorem integral_markovPolicyWeight_eq {n : ℕ} (hn : 0 < n) (pAvg : unitInterval)
    (i : Fin n) :
    ∫ ω, markovPolicyWeight (selectedFinset ω) i ∂bernoulliSelectMeasure n pAvg =
      (1 - (1 - (pAvg : ℝ)) ^ n) / (n : ℝ) := by
  let _ : IsProbabilityMeasure (bernoulliSelectMeasure n pAvg) :=
    isProbabilityMeasure_bernoulliSelectMeasure n pAvg
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum :
      ∑ j : Fin n, ∫ ω, markovPolicyWeight (selectedFinset ω) j ∂bernoulliSelectMeasure n pAvg =
        1 - (1 - (pAvg : ℝ)) ^ n := by
    rw [← integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [sum_markovPolicyWeight_eq_indicator]
    exact integral_indicator_nonempty_selectedFinset n pAvg
  have hsymm :
      ∑ j : Fin n, ∫ ω, markovPolicyWeight (selectedFinset ω) j ∂bernoulliSelectMeasure n pAvg =
        (n : ℝ) *
          ∫ ω, markovPolicyWeight (selectedFinset ω) i ∂bernoulliSelectMeasure n pAvg := by
    have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ∫ ω, markovPolicyWeight (selectedFinset ω) j ∂bernoulliSelectMeasure n pAvg =
          ∫ ω, markovPolicyWeight (selectedFinset ω) i ∂bernoulliSelectMeasure n pAvg :=
      fun j _ ↦ integral_markovPolicyWeight_symm pAvg j i
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsymm] at hsum
  exact eq_div_of_mul_eq hn_ne (by linarith)

/-! ### Exact Variance Formulas under the Three Empty-Subset Conventions -/

/-- Under independent `Bernoulli(pAvg)` client selection (`bernoulliSelectMeasure n pAvg`) with
`markovPolicyWeight (selectedFinset ω) i` (`0` when no client is selected), the total weight
variance across `n > 0` clients is
`∑_{s=1}^n (1/s) choose(n, s) pAvg^s (1 - pAvg)^(n - s) - (1 - (1 - pAvg)^n)^2 / n`. -/
theorem th5_zero_on_empty_variance {n : ℕ} (hn : 0 < n) (pAvg : unitInterval) :
    totalWeightVariance (bernoulliSelectMeasure n pAvg)
        (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) =
      ∑ s ∈ Finset.Icc 1 n,
          (1 / (s : ℝ)) * (Nat.choose n s : ℝ) * (pAvg : ℝ) ^ s * (1 - (pAvg : ℝ)) ^ (n - s) -
        (1 - (1 - (pAvg : ℝ)) ^ n) ^ 2 / (n : ℝ) := by
  let _ : IsProbabilityMeasure (bernoulliSelectMeasure n pAvg) :=
    isProbabilityMeasure_bernoulliSelectMeasure n pAvg
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [totalWeightVariance_def]
  have hmem : ∀ i : Fin n,
      MemLp (fun ω : Fin n → Bool ↦ markovPolicyWeight (selectedFinset ω) i) 2
        (bernoulliSelectMeasure n pAvg) := fun _ ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hvar : ∀ i : Fin n,
      ProbabilityTheory.variance (fun ω ↦ markovPolicyWeight (selectedFinset ω) i)
          (bernoulliSelectMeasure n pAvg) =
        (∫ ω, (markovPolicyWeight (selectedFinset ω) i) ^ 2 ∂bernoulliSelectMeasure n pAvg) -
          (∫ ω, markovPolicyWeight (selectedFinset ω) i ∂bernoulliSelectMeasure n pAvg) ^ 2 :=
    fun i ↦ variance_eq_sub (hmem i)
  simp_rw [hvar, Finset.sum_sub_distrib]
  congr 1
  · rw [← integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [sum_markovPolicyWeight_sq_eq_inv_card]
    exact integral_inv_card_selectedFinset n pAvg
  · simp only [integral_markovPolicyWeight_eq hn pAvg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]

/-- Under forced fallback selection (`forcedSelectMeasure n pAvg` and `forcedMarkovPolicyWeight`),
where an empty Bernoulli draw is replaced by a uniformly chosen singleton client from `Fin n`,
the total weight variance across `n > 0` clients equals
`th5PaperFormula n pAvg + (1 - pAvg)^n`. -/
theorem th5_forced_selection_variance {n : ℕ} (hn : 0 < n) (pAvg : unitInterval) :
    totalWeightVariance (forcedSelectMeasure n pAvg) forcedMarkovPolicyWeight =
      th5PaperFormula n (pAvg : ℝ) + (1 - (pAvg : ℝ)) ^ n := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : IsProbabilityMeasure (bernoulliSelectMeasure n pAvg) :=
    isProbabilityMeasure_bernoulliSelectMeasure n pAvg
  let _ : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    isProbabilityMeasure_uniformOfFinset_univ
  let _ : IsProbabilityMeasure (forcedSelectMeasure n pAvg) :=
    isProbabilityMeasure_forcedSelectMeasure hn pAvg
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [totalWeightVariance_def]
  have hmem : ∀ i : Fin n,
      MemLp (forcedMarkovPolicyWeight i) 2 (forcedSelectMeasure n pAvg) := fun _ ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hvar : ∀ i : Fin n,
      ProbabilityTheory.variance (forcedMarkovPolicyWeight i) (forcedSelectMeasure n pAvg) =
        (∫ p, (forcedMarkovPolicyWeight i p) ^ 2 ∂forcedSelectMeasure n pAvg) -
          (∫ p, forcedMarkovPolicyWeight i p ∂forcedSelectMeasure n pAvg) ^ 2 :=
    fun i ↦ variance_eq_sub (hmem i)
  simp_rw [hvar, Finset.sum_sub_distrib]
  have hsum2_pt : ∀ p : (Fin n → Bool) × Fin n,
      ∑ i : Fin n, (forcedMarkovPolicyWeight i p) ^ 2 =
        1 / ((selectedFinset p.1).card : ℝ) +
          if (selectedFinset p.1).Nonempty then 0 else 1 := by
    intro p
    by_cases hne : (selectedFinset p.1).Nonempty
    · have hw_eq : ∀ i : Fin n,
          forcedMarkovPolicyWeight i p = markovPolicyWeight (selectedFinset p.1) i :=
        fun i ↦ by simp [forcedMarkovPolicyWeight_def, hne]
      simp_rw [hw_eq]
      rw [sum_markovPolicyWeight_sq_eq_inv_card]
      simp [hne]
    · have hemp : selectedFinset p.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hw_eq : ∀ i : Fin n,
          forcedMarkovPolicyWeight i p = markovPolicyWeight ({p.2} : Finset (Fin n)) i :=
        fun i ↦ by simp [forcedMarkovPolicyWeight_def, hne]
      simp_rw [hw_eq]
      rw [Finset.sum_eq_single p.2]
      · rw [markovPolicyWeight_of_mem (Finset.mem_singleton_self p.2)]
        simp [hemp]
      · intro i _ hip
        rw [markovPolicyWeight_of_notMem (Finset.notMem_singleton.mpr hip), sq, zero_mul]
      · intro hp2
        exact absurd (Finset.mem_univ p.2) hp2
  have hmean_i : ∀ i : Fin n,
      ∫ p, forcedMarkovPolicyWeight i p ∂forcedSelectMeasure n pAvg = 1 / (n : ℝ) := by
    intro i
    have hinner_eval : ∀ ω : Fin n → Bool,
        ∫ k : Fin n, forcedMarkovPolicyWeight i (ω, k) ∂Measure.uniformOfFinset Finset.univ =
          markovPolicyWeight (selectedFinset ω) i +
            if (selectedFinset ω).Nonempty then 0 else 1 / (n : ℝ) := by
      intro ω
      rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_uniformOn_finset,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      by_cases hne : (selectedFinset ω).Nonempty
      · simp only [forcedMarkovPolicyWeight_def, hne, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
        exact inv_mul_cancel_left₀ hn_ne _
      · have hemp : selectedFinset ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp only [forcedMarkovPolicyWeight_def, hne, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [markovPolicyWeight_of_mem (Finset.mem_singleton_self i), hemp,
            markovPolicyWeight_of_notMem (Finset.notMem_empty i)]
          simp [one_div]
        · intro k _ hki
          exact markovPolicyWeight_of_notMem (Finset.notMem_singleton.mpr hki.symm)
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    have hpi_eval : ∫ p, forcedMarkovPolicyWeight i p ∂forcedSelectMeasure n pAvg =
        (∫ ω, markovPolicyWeight (selectedFinset ω) i ∂bernoulliSelectMeasure n pAvg) +
          (1 / (n : ℝ)) * (1 - (1 - (1 - (pAvg : ℝ)) ^ n)) := by
      rw [forcedSelectMeasure_def, integral_prod _ Integrable.of_finite]
      simp_rw [hinner_eval]
      rw [integral_add Integrable.of_finite Integrable.of_finite]
      congr 1
      have hcomp :
          (fun ω : Fin n → Bool ↦
            if (selectedFinset ω).Nonempty then (0 : ℝ) else 1 / (n : ℝ)) =
            fun ω ↦ (1 / (n : ℝ)) *
              (1 - if (selectedFinset ω).Nonempty then (1 : ℝ) else 0) := by
        ext ω
        by_cases hne : (selectedFinset ω).Nonempty <;> simp [hne]
      simp_rw [hcomp]
      rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
        integral_const, probReal_univ, one_smul, integral_indicator_nonempty_selectedFinset]
    rw [hpi_eval, integral_markovPolicyWeight_eq hn pAvg i]
    ring
  have hsum2_int :
      ∑ i : Fin n, ∫ p, (forcedMarkovPolicyWeight i p) ^ 2 ∂forcedSelectMeasure n pAvg =
        (∑ s ∈ Finset.Icc 1 n,
          (1 / (s : ℝ)) * (Nat.choose n s : ℝ) * (pAvg : ℝ) ^ s * (1 - (pAvg : ℝ)) ^ (n - s)) +
          (1 - (pAvg : ℝ)) ^ n := by
    rw [← integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [hsum2_pt]
    rw [forcedSelectMeasure_def, integral_prod _ Integrable.of_finite]
    have hconst_inner : ∀ x : Fin n → Bool,
        (∫ _y : Fin n, (1 / ((selectedFinset x).card : ℝ) +
          if (selectedFinset x).Nonempty then 0 else 1) ∂Measure.uniformOfFinset Finset.univ) =
        1 / ((selectedFinset x).card : ℝ) +
          if (selectedFinset x).Nonempty then 0 else 1 := fun _ ↦ by
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hconst_inner]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_inv_card_selectedFinset]
    congr 1
    have hcomp :
        (fun ω : Fin n → Bool ↦ if (selectedFinset ω).Nonempty then (0 : ℝ) else 1) =
          fun ω ↦ 1 - if (selectedFinset ω).Nonempty then (1 : ℝ) else 0 := by
      ext ω
      by_cases hne : (selectedFinset ω).Nonempty <;> simp [hne]
    simp_rw [hcomp]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_indicator_nonempty_selectedFinset]
    ring
  rw [hsum2_int]
  simp only [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    th5PaperFormula_def]
  field_simp [hn_ne]
  ring

/-- Conditioning `bernoulliSelectMeasure n pAvg` on the nonempty-selection event
`nonemptySelectEvent n` (for `0 < n` and `0 < (pAvg : ℝ)`) yields total weight variance
`(1 / (1 - (1 - pAvg)^n)) * ∑_{s=1}^n (1/s) choose(n, s) pAvg^s (1 - pAvg)^(n - s) - 1 / n`. -/
theorem th5_conditioned_pos_variance {n : ℕ} (hn : 0 < n) {pAvg : unitInterval}
    (hp : 0 < (pAvg : ℝ)) :
    totalWeightVariance (condNonemptySelectMeasure n pAvg)
        (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) =
      (1 / (1 - (1 - (pAvg : ℝ)) ^ n)) *
          (∑ s ∈ Finset.Icc 1 n,
            (1 / (s : ℝ)) * (Nat.choose n s : ℝ) *
              (pAvg : ℝ) ^ s * (1 - (pAvg : ℝ)) ^ (n - s)) -
        1 / (n : ℝ) := by
  let _ : IsProbabilityMeasure (bernoulliSelectMeasure n pAvg) :=
    isProbabilityMeasure_bernoulliSelectMeasure n pAvg
  let _ : IsProbabilityMeasure (condNonemptySelectMeasure n pAvg) :=
    isProbabilityMeasure_condNonemptySelectMeasure hn hp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden_pos := one_sub_one_sub_pow_pos hn hp
  have hden_ne : 1 - (1 - (pAvg : ℝ)) ^ n ≠ 0 := hden_pos.ne'
  have hreal_ev := bernoulliSelectMeasure_real_nonempty n pAvg
  have hmeas_ev : MeasurableSet (nonemptySelectEvent n) := MeasurableSet.of_discrete
  have hint_cond : ∀ f : (Fin n → Bool) → ℝ,
      ∫ ω, f ω ∂condNonemptySelectMeasure n pAvg =
        (1 / (1 - (1 - (pAvg : ℝ)) ^ n)) *
          ∫ ω in nonemptySelectEvent n, f ω ∂bernoulliSelectMeasure n pAvg := by
    intro f
    rw [condNonemptySelectMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def, hreal_ev, one_div]
  rw [totalWeightVariance_def]
  have hmem : ∀ i : Fin n,
      MemLp (fun ω : Fin n → Bool ↦ markovPolicyWeight (selectedFinset ω) i) 2
        (condNonemptySelectMeasure n pAvg) := fun _ ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hvar : ∀ i : Fin n,
      ProbabilityTheory.variance (fun ω ↦ markovPolicyWeight (selectedFinset ω) i)
          (condNonemptySelectMeasure n pAvg) =
        (∫ ω, (markovPolicyWeight (selectedFinset ω) i) ^ 2
            ∂condNonemptySelectMeasure n pAvg) -
          (∫ ω, markovPolicyWeight (selectedFinset ω) i
            ∂condNonemptySelectMeasure n pAvg) ^ 2 :=
    fun i ↦ variance_eq_sub (hmem i)
  simp_rw [hvar, Finset.sum_sub_distrib]
  have hmean_i : ∀ i : Fin n,
      ∫ ω, markovPolicyWeight (selectedFinset ω) i ∂condNonemptySelectMeasure n pAvg =
        1 / (n : ℝ) := by
    intro i
    rw [hint_cond]
    have hset_eq :
        ∫ ω in nonemptySelectEvent n,
            markovPolicyWeight (selectedFinset ω) i ∂bernoulliSelectMeasure n pAvg =
          ∫ ω, markovPolicyWeight (selectedFinset ω) i ∂bernoulliSelectMeasure n pAvg := by
      rw [← integral_indicator hmeas_ev]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      by_cases hne : (selectedFinset ω).Nonempty
      · simp [Set.indicator, hne]
      · have hemp : selectedFinset ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hnot : ω ∉ nonemptySelectEvent n := hne
        rw [Set.indicator_of_notMem hnot, hemp]
        exact (markovPolicyWeight_of_notMem (Finset.notMem_empty i)).symm
    rw [hset_eq, integral_markovPolicyWeight_eq hn pAvg i]
    field_simp [hden_ne, hn_ne]
  have hsum2 :
      ∑ i : Fin n,
          ∫ ω, (markovPolicyWeight (selectedFinset ω) i) ^ 2
            ∂condNonemptySelectMeasure n pAvg =
        (1 / (1 - (1 - (pAvg : ℝ)) ^ n)) *
          ∑ s ∈ Finset.Icc 1 n,
            (1 / (s : ℝ)) * (Nat.choose n s : ℝ) *
              (pAvg : ℝ) ^ s * (1 - (pAvg : ℝ)) ^ (n - s) := by
    rw [← integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite), hint_cond]
    congr 1
    simp_rw [sum_markovPolicyWeight_sq_eq_inv_card]
    rw [← integral_indicator hmeas_ev, ← integral_inv_card_selectedFinset]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hne : (selectedFinset ω).Nonempty
    · simp [Set.indicator, hne]
    · have hnot : ω ∉ nonemptySelectEvent n := hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [Set.indicator, hnot, hne]
  rw [hsum2]
  simp only [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

/-- At the deterministic boundary `pAvg = 1` (`0 < n`), every client is selected almost surely so
the empty-selection probability vanishes and both `totalWeightVariance` and `th5PaperFormula n 1`
equal `0`. -/
theorem th5_eq_paper_at_one {n : ℕ} (hn : 0 < n) :
    totalWeightVariance (bernoulliSelectMeasure n 1)
        (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) = 0 ∧
      th5PaperFormula n 1 = 0 := by
  have hvar := th5_zero_on_empty_variance hn 1
  simp only [Set.Icc.coe_one, sub_self, zero_pow hn.ne', sub_zero, one_pow] at hvar
  have hsum_one :
      ∑ s ∈ Finset.Icc 1 n,
        (1 / (s : ℝ)) * (Nat.choose n s : ℝ) * (1 : ℝ) * (0 : ℝ) ^ (n - s) =
      1 / (n : ℝ) := by
    rw [Finset.sum_eq_single n]
    · simp [Nat.choose_self]
    · intro s hs hne
      have hlt : s < n := lt_of_le_of_ne (Finset.mem_Icc.mp hs).2 hne
      have hsub : n - s ≠ 0 := by omega
      simp [zero_pow hsub]
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hmem
  rw [hsum_one, sub_self] at hvar
  refine ⟨hvar, ?_⟩
  rw [th5PaperFormula_def]
  simp only [sub_self, one_pow]
  rw [hsum_one, sub_self]

/-! ### Steady-State AoI Markov Chain Bridges -/

/-- Steady-state AoI zero-on-empty variance: for an `(m' + 1)`-state Markov policy `p` in
`[0, 1]` and stationary distribution `π` (`IsProbDist π`) across `n > 0` independent clients,
the total weight variance under `aoiAvgSelectionUnitProb hp hπ` equals the exact zero-on-empty
binomial formula in `aoiAvgSelectionProb m' p π`. -/
theorem th5_aoi_zero_on_empty_variance (m' : ℕ) {n : ℕ} (hn : 0 < n)
    {p π : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1) (hπ : IsProbDist π) :
    totalWeightVariance (bernoulliSelectMeasure n (aoiAvgSelectionUnitProb hp hπ))
        (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) =
      ∑ s ∈ Finset.Icc 1 n,
          (1 / (s : ℝ)) * (Nat.choose n s : ℝ) *
            (aoiAvgSelectionProb m' p π) ^ s *
            (1 - aoiAvgSelectionProb m' p π) ^ (n - s) -
        (1 - (1 - aoiAvgSelectionProb m' p π) ^ n) ^ 2 / (n : ℝ) := by
  simpa using th5_zero_on_empty_variance hn (aoiAvgSelectionUnitProb hp hπ)

/-- Steady-state AoI forced-selection variance: for an `(m' + 1)`-state Markov policy `p` in
`[0, 1]` and stationary distribution `π` (`IsProbDist π`) across `n > 0` independent clients,
the forced-selection total weight variance equals
`th5PaperFormula n (aoiAvgSelectionProb m' p π) + (1 - aoiAvgSelectionProb m' p π)^n`. -/
theorem th5_aoi_forced_selection_variance (m' : ℕ) {n : ℕ} (hn : 0 < n)
    {p π : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1) (hπ : IsProbDist π) :
    totalWeightVariance (forcedSelectMeasure n (aoiAvgSelectionUnitProb hp hπ))
        forcedMarkovPolicyWeight =
      th5PaperFormula n (aoiAvgSelectionProb m' p π) +
        (1 - aoiAvgSelectionProb m' p π) ^ n := by
  simpa using th5_forced_selection_variance hn (aoiAvgSelectionUnitProb hp hπ)

/-- Steady-state AoI conditioned-on-nonempty variance: when `0 < aoiAvgSelectionProb m' p π`,
conditioning independent steady-state selection on `nonemptySelectEvent n` yields the rescaled
binomial variance in `aoiAvgSelectionProb m' p π`. -/
theorem th5_aoi_conditioned_pos_variance (m' : ℕ) {n : ℕ} (hn : 0 < n)
    {p π : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1) (hπ : IsProbDist π)
    (hp_pos : 0 < aoiAvgSelectionProb m' p π) :
    totalWeightVariance (condNonemptySelectMeasure n (aoiAvgSelectionUnitProb hp hπ))
        (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) =
      (1 / (1 - (1 - aoiAvgSelectionProb m' p π) ^ n)) *
          (∑ s ∈ Finset.Icc 1 n,
            (1 / (s : ℝ)) * (Nat.choose n s : ℝ) *
              (aoiAvgSelectionProb m' p π) ^ s *
              (1 - aoiAvgSelectionProb m' p π) ^ (n - s)) -
        1 / (n : ℝ) := by
  have hp_coe : 0 < (aoiAvgSelectionUnitProb hp hπ : ℝ) := by simpa using hp_pos
  simpa using th5_conditioned_pos_variance hn hp_coe

/-! ### Counterexamples to the Unadjusted Binomial Formula -/

/-- At `n = 2` and `pAvg = 1 / 10`, `th5PaperFormula 2 (1 / 10)` evaluates to `-63 / 200 < 0`,
whereas `totalWeightVariance` is nonnegative as a finite sum of variances. -/
theorem th5_paper_formula_neg_counterexample :
    th5PaperFormula 2 (1 / 10 : ℝ) = -63 / 200 ∧
      th5PaperFormula 2 (1 / 10 : ℝ) < 0 := by
  have hval : th5PaperFormula 2 (1 / 10 : ℝ) = -63 / 200 := by
    rw [th5PaperFormula_def]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num
  exact ⟨hval, by linarith⟩

/-- At `n = 2` and `pAvg = 1 / 2`, the forced-selection total weight variance is `3 / 8` whereas
`th5PaperFormula 2 (1 / 2)` evaluates to `1 / 8`. -/
theorem th5_forced_selection_mismatch :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    totalWeightVariance (forcedSelectMeasure 2 pHalf) forcedMarkovPolicyWeight = 3 / 8 ∧
      th5PaperFormula 2 (1 / 2 : ℝ) = 1 / 8 := by
  intro pHalf
  have hpaper : th5PaperFormula 2 (1 / 2 : ℝ) = 1 / 8 := by
    rw [th5PaperFormula_def]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num
  have hforced := th5_forced_selection_variance (by decide : 0 < 2) pHalf
  change totalWeightVariance (forcedSelectMeasure 2 pHalf) forcedMarkovPolicyWeight =
      th5PaperFormula 2 (1 / 2 : ℝ) + (1 - (1 / 2 : ℝ)) ^ 2 at hforced
  rw [hpaper] at hforced
  exact ⟨by linarith, hpaper⟩

/-- Simultaneous mismatch of all three empty-subset conventions at `n = 2`, `m' = 1`, and
`p = ![1 / 2, 1 / 2]` (with stationary distribution `aoiStationaryDist 1 p = ![1 / 2, 1 / 2]`
and steady-state selection probability `aoiAvgSelectionProb 1 p π = 1 / 2`):
- zero-on-empty `totalWeightVariance` equals `11 / 32`,
- forced-selection `totalWeightVariance` equals `3 / 8`,
- conditioned-on-nonempty `totalWeightVariance` equals `1 / 3`,
- `th5PaperFormula 2 (1 / 2)` equals `1 / 8`, so all three conventions strictly differ from
  `th5PaperFormula 2 (1 / 2)`. -/
theorem th5_all_conventions_mismatch :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let π : Fin 2 → ℝ := aoiStationaryDist 1 p
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    IsProbDist π ∧
      aoiAvgSelectionProb 1 p π = 1 / 2 ∧
      totalWeightVariance (bernoulliSelectMeasure 2 pHalf)
          (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) = 11 / 32 ∧
      totalWeightVariance (forcedSelectMeasure 2 pHalf) forcedMarkovPolicyWeight = 3 / 8 ∧
      totalWeightVariance (condNonemptySelectMeasure 2 pHalf)
          (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) = 1 / 3 ∧
      th5PaperFormula 2 (1 / 2 : ℝ) = 1 / 8 := by
  intro p π pHalf
  have hsurv1 : aoiSurvival 1 p 1 = 1 / 2 := by
    rw [aoiSurvival_succ 1 p (Nat.zero_le 1), aoiSurvival_zero]; norm_num [p]
  have hunnorm0 : aoiStationaryUnnorm 1 p 0 = 1 := by rw [aoiStationaryUnnorm_def]; simp
  have hunnorm1 : aoiStationaryUnnorm 1 p 1 = 1 := by
    rw [aoiStationaryUnnorm_def]
    simp only [Fin.val_one, lt_self_iff_false, ↓reduceIte, hsurv1, p]; norm_num
  have hnorm : aoiNormConst 1 p = 2 := by
    rw [aoiNormConst_def, Fin.sum_univ_two, hunnorm0, hunnorm1]; norm_num
  have hπ_val : ∀ a : Fin 2, π a = 1 / 2 := fun a ↦ by
    fin_cases a <;> simp [π, aoiStationaryDist_def, hunnorm0, hunnorm1, hnorm]
  have hπ_prob : IsProbDist π := by
    rw [isProbDist_iff, Fin.sum_univ_two, hπ_val 0, hπ_val 1]
    exact ⟨fun a ↦ by rw [hπ_val a]; norm_num, by norm_num⟩
  have hp_avg : aoiAvgSelectionProb 1 p π = 1 / 2 := by
    rw [aoiAvgSelectionProb_def, Fin.sum_univ_two, hπ_val 0, hπ_val 1]; norm_num [p]
  have hpHalf : (pHalf : ℝ) = 1 / 2 := rfl
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hzero := th5_zero_on_empty_variance (by decide : 0 < 2) pHalf
  have hzero_val : totalWeightVariance (bernoulliSelectMeasure 2 pHalf)
      (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) = 11 / 32 := by
    rw [hIcc, Finset.sum_pair (by decide), hpHalf] at hzero
    norm_num at hzero; exact hzero
  have ⟨hforced_val, hpaper_val⟩ := th5_forced_selection_mismatch
  have hcond := th5_conditioned_pos_variance (by decide : 0 < 2) (by rw [hpHalf]; norm_num)
  have hcond_val : totalWeightVariance (condNonemptySelectMeasure 2 pHalf)
      (fun i ω ↦ markovPolicyWeight (selectedFinset ω) i) = 1 / 3 := by
    rw [hIcc, Finset.sum_pair (by decide), hpHalf] at hcond
    norm_num at hcond; exact hcond
  exact ⟨hπ_prob, hp_avg, hzero_val, hforced_val, hcond_val, hpaper_val⟩

end MarkovPolicy

end Papers.arxiv_2505_05099
