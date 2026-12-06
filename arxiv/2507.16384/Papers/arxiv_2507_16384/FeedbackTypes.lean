module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sturma, Michèle Wigger, "Typicality
   with Feedback", arXiv:2507.16384 (v1), https://arxiv.org/abs/2507.16384v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Types, Adaptive Feedback Strategies, and Score Processes

Core definitions and foundational API for Section 2 of *Typicality with Feedback*
(`arXiv:2507.16384v1`): empirical counts and types on finite sequences, adaptive causal feedback
strategies `FeedbackStrategy`, the induced channel output distribution `feedbackOutputPMF`,
cumulative deviation scores `prefixScore` and `feedbackScore`, excess-score probability
`feedbackExceedProb`, the repaired optimal strategy `optimalStrategy`, and a compiling
counterexample demonstrating why the paper's strict threshold `< nμ` fails to maximize
`feedbackExceedProb`.

## Main declarations

- `empCount`, `empType`, `jointEmpType`, `tripleEmpType` and their marginal/sum identities.
- `FeedbackStrategy`, `strategyInputs`, `prefixInputs`.
- `feedbackOutputWeight`, `feedbackOutputPMF`, `feedbackOutputPMF_apply`,
  `toReal_feedbackOutputPMF_apply`.
- `prefixScore`, `feedbackScore`, `feedbackScore_eq_empType_sub`, `feedbackExceedProb`,
  `feedbackExceedProb_eq_measureReal`.
- `optimalStrategy`, `optimalStrategy_apply`, `feedbackScore_optimalStrategy_exceed_iff`,
  `strictThresholdStrategy`, `strictThresholdStrategy_apply`,
  `strictThresholdStrategy_not_maximizer`.

## Source correspondence

In `main.tex` (`arXiv:2507.16384v1`):
- Notation (`main.tex:121-139`): `empCount`, `empType`, `jointEmpType`, `tripleEmpType`.
- Section 2 (`main.tex:149-178`): `FeedbackStrategy`, `strategyInputs`, `feedbackOutputPMF`,
  `feedbackScore`, `feedbackScore_eq_empType_sub`, `feedbackExceedProb`.
- Lemma 2, Eq. (7) (`main.tex:199-206`):
  `optimalStrategy` (repaired `≤ nμ`), `strictThresholdStrategy` (literal `< nμ`),
  `strictThresholdStrategy_not_maximizer`.

## Formalization Notes

- In Lemma 2 (`main.tex:202`, Eq. (7)), the threshold
  condition for feeding symbol `a` is written strictly as `|s_{k-1}| < nμ`, whereas the proof at
  `main.tex:279` uses `|s_k| ≤ nμ`. Under strict `< nμ`, `strictThresholdStrategy_not_maximizer`
  shows on `X = Bool`, `Y = Bool`, `n = 2`, `μ = 1/4` with `W = BSC(1/2)` that `h*` achieves
  exceedance probability `0` while the constant strategy `a` achieves `1/2`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_16384

/-! ### Empirical counts and empirical types -/

section EmpiricalTypes

variable {α β γ : Type*}

/-- Number of coordinates `i : Fin n` where sequence `x` equals `a`. -/
@[expose, nolint defsWithUnderscore]
def empCount [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = a).card

/-- Definitional unfolding of `empCount`. -/
lemma empCount_def [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empCount x a = (Finset.univ.filter fun i ↦ x i = a).card := rfl

/-- Indicator-sum formula for `empCount`. -/
theorem empCount_eq_sum_ite [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    (empCount x a : ℝ) = ∑ i : Fin n, if x i = a then (1 : ℝ) else 0 := by
  rw [empCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Empirical type `π_{x^n}(a) = empCount x a / n` on a length-`n` sequence. -/
@[expose, nolint defsWithUnderscore]
def empType [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℝ :=
  (empCount x a : ℝ) / (n : ℝ)

/-- Definitional unfolding of `empType`. -/
lemma empType_def [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empType x a = (empCount x a : ℝ) / (n : ℝ) := rfl

/-- Every empirical type value is nonnegative. -/
theorem empType_nonneg [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    0 ≤ empType x a := by
  rw [empType_def]; positivity

/-- Every empirical type value is at most `1`. -/
theorem empType_le_one [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empType x a ≤ 1 := by
  rw [empType_def]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    have hcard : empCount x a ≤ n := by
      rw [empCount_def]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    exact_mod_cast hcard

/-- Indicator-sum formula for `empType`. -/
theorem empType_eq_div_sum_ite [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empType x a = (∑ i : Fin n, if x i = a then (1 : ℝ) else 0) / (n : ℝ) := by
  rw [empType_def, empCount_eq_sum_ite]

/-- On a finite alphabet and positive blocklength `0 < n`, empirical type sums to `1`. -/
theorem sum_empType_eq_one [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) : ∑ a : α, empType x a = 1 := by
  simp_rw [empType_eq_div_sum_ite, ← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ)]
  have h1 : ∀ i : Fin n, (∑ a : α, if x i = a then (1 : ℝ) else 0) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single (x i)]
    · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hb h.symm)
    · intro hmem; exact False.elim (hmem (Finset.mem_univ (x i)))
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- Joint empirical type `π_{x^n, y^n}(a, b)` of a pair of length-`n` sequences. -/
@[expose, nolint defsWithUnderscore]
def jointEmpType [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (a : α) (b : β) : ℝ :=
  empType (fun i ↦ (x i, y i)) (a, b)

/-- Definitional unfolding of `jointEmpType`. -/
lemma jointEmpType_def [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (a : α) (b : β) :
    jointEmpType x y a b = empType (fun i ↦ (x i, y i)) (a, b) := rfl

/-- Indicator-sum formula for `jointEmpType`. -/
theorem jointEmpType_eq_div_sum_ite [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (a : α) (b : β) :
    jointEmpType x y a b =
      (∑ i : Fin n, if x i = a ∧ y i = b then (1 : ℝ) else 0) / (n : ℝ) := by
  rw [jointEmpType_def, empType_eq_div_sum_ite]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Prod.ext_iff]

/-- Every joint empirical type value is nonnegative. -/
theorem jointEmpType_nonneg [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (a : α) (b : β) : 0 ≤ jointEmpType x y a b :=
  empType_nonneg _ _

/-- Summing `jointEmpType x y a b` over `b : β` recovers the marginal type `empType x a`. -/
theorem sum_jointEmpType_snd [Fintype β] [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (a : α) :
    ∑ b : β, jointEmpType x y a b = empType x a := by
  simp_rw [jointEmpType_eq_div_sum_ite, ← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ), empType_eq_div_sum_ite]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x i = a
  · rw [Finset.sum_eq_single (y i)]
    · simp [hx]
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hb h.2.symm)
    · intro hmem; exact False.elim (hmem (Finset.mem_univ (y i)))
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h.1)

/-- Triple empirical type `π_{x^n, y^n, s^n}(a, b, c)` on three length-`n` sequences. -/
@[expose, nolint defsWithUnderscore]
def tripleEmpType [DecidableEq α] [DecidableEq β] [DecidableEq γ] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (s : Fin n → γ) (a : α) (b : β) (c : γ) : ℝ :=
  empType (fun i ↦ (x i, y i, s i)) (a, b, c)

/-- Definitional unfolding of `tripleEmpType`. -/
lemma tripleEmpType_def [DecidableEq α] [DecidableEq β] [DecidableEq γ] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (s : Fin n → γ) (a : α) (b : β) (c : γ) :
    tripleEmpType x y s a b c = empType (fun i ↦ (x i, y i, s i)) (a, b, c) := rfl

/-- Indicator-sum formula for `tripleEmpType`. -/
theorem tripleEmpType_eq_div_sum_ite [DecidableEq α] [DecidableEq β] [DecidableEq γ] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (s : Fin n → γ) (a : α) (b : β) (c : γ) :
    tripleEmpType x y s a b c =
      (∑ i : Fin n, if x i = a ∧ y i = b ∧ s i = c then (1 : ℝ) else 0) / (n : ℝ) := by
  rw [tripleEmpType_def, empType_eq_div_sum_ite]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Prod.ext_iff]

/-- Summing `tripleEmpType x y s a b c` over `c : γ` recovers `jointEmpType x y a b`. -/
theorem sum_tripleEmpType_thd [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {n : ℕ} (x : Fin n → α) (y : Fin n → β) (s : Fin n → γ) (a : α) (b : β) :
    ∑ c : γ, tripleEmpType x y s a b c = jointEmpType x y a b := by
  simp_rw [tripleEmpType_eq_div_sum_ite, ← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ), jointEmpType_eq_div_sum_ite]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxy : x i = a ∧ y i = b
  · rw [Finset.sum_eq_single (s i)]
    · simp [hxy]
    · intro c _ hc; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hc h.2.2.symm)
    · intro hmem; exact False.elim (hmem (Finset.mem_univ (s i)))
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxy h)]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hxy ⟨h.1, h.2.1⟩)

end EmpiricalTypes

/-! ### Adaptive causal feedback strategies and induced output laws -/

section FeedbackStrategies

variable {X Y : Type*}

/-- Causal feedback strategy of blocklength `n`: at channel use `i : Fin n`, the encoder
chooses an input symbol in `X` as a function of past channel outputs `Fin i.1 → Y`. -/
@[nolint defsWithUnderscore]
abbrev FeedbackStrategy (X Y : Type*) (n : ℕ) : Type _ :=
  ∀ i : Fin n, (Fin i.1 → Y) → X

/-- Sequence of channel inputs `X_1, ..., X_n` produced by feedback strategy `h` along output
trajectory `y : Fin n → Y`. -/
@[expose, nolint defsWithUnderscore]
def strategyInputs {n : ℕ} (h : FeedbackStrategy X Y n) (y : Fin n → Y) (i : Fin n) : X :=
  h i (fun j : Fin i.1 ↦ y ⟨j.1, j.2.trans i.isLt⟩)

/-- Definitional unfolding of `strategyInputs`. -/
lemma strategyInputs_def {n : ℕ} (h : FeedbackStrategy X Y n) (y : Fin n → Y) (i : Fin n) :
    strategyInputs h y i = h i (fun j : Fin i.1 ↦ y ⟨j.1, j.2.trans i.isLt⟩) := rfl

/-- `strategyInputs h y i` depends only on the strict prefix `y|_{< i}`. -/
theorem strategyInputs_congr_prefix {n : ℕ} (h : FeedbackStrategy X Y n)
    {y y' : Fin n → Y} (i : Fin n) (hpre : ∀ j : Fin i.1, y ⟨j.1, j.2.trans i.isLt⟩ =
      y' ⟨j.1, j.2.trans i.isLt⟩) :
    strategyInputs h y i = strategyInputs h y' i := by
  rw [strategyInputs_def, strategyInputs_def]; congr 1; exact funext hpre

/-- First `k` channel inputs produced by feedback strategy `h` along prefix `y : Fin k → Y`. -/
@[expose, nolint defsWithUnderscore]
def prefixInputs {n : ℕ} (h : FeedbackStrategy X Y n) {k : ℕ} (hk : k ≤ n)
    (y : Fin k → Y) (i : Fin k) : X :=
  h ⟨i.1, i.2.trans_le hk⟩ (fun j : Fin i.1 ↦ y ⟨j.1, j.2.trans i.isLt⟩)

/-- Definitional unfolding of `prefixInputs`. -/
lemma prefixInputs_def {n : ℕ} (h : FeedbackStrategy X Y n) {k : ℕ} (hk : k ≤ n)
    (y : Fin k → Y) (i : Fin k) :
    prefixInputs h hk y i =
      h ⟨i.1, i.2.trans_le hk⟩ (fun j : Fin i.1 ↦ y ⟨j.1, j.2.trans i.isLt⟩) := rfl

/-- Prefix inputs on a restricted full trajectory agree with `strategyInputs`. -/
theorem prefixInputs_restrict {n : ℕ} (h : FeedbackStrategy X Y n) {k : ℕ} (hk : k ≤ n)
    (y : Fin n → Y) (i : Fin k) :
    prefixInputs h hk (fun j : Fin k ↦ y ⟨j.1, j.2.trans_le hk⟩) i =
      strategyInputs h y ⟨i.1, i.2.trans_le hk⟩ := rfl

/-- Prefix inputs at index `i.castSucc` agree with `prefixInputs` on `Fin.init`. -/
theorem prefixInputs_castSucc {n : ℕ} (h : FeedbackStrategy X Y n) {k : ℕ} (hk : k + 1 ≤ n)
    (y : Fin (k + 1) → Y) (i : Fin k) :
    prefixInputs h hk y i.castSucc =
      prefixInputs h (Nat.le_of_succ_le hk) (Fin.init y) i := rfl

/-- Prefix input at index `Fin.last k` is `h` evaluated on `Fin.init y`. -/
theorem prefixInputs_last {n : ℕ} (h : FeedbackStrategy X Y n) {k : ℕ} (hk : k + 1 ≤ n)
    (y : Fin (k + 1) → Y) :
    prefixInputs h hk y (Fin.last k) = h ⟨k, hk⟩ (Fin.init y) := rfl

/-- Induced output trajectory probability weight `∏ i, W (strategyInputs h y i) (y i)`. -/
@[expose, nolint defsWithUnderscore]
def feedbackOutputWeight (W : DiscreteChannel X Y) {n : ℕ}
    (h : FeedbackStrategy X Y n) (y : Fin n → Y) : ℝ≥0∞ :=
  ∏ i : Fin n, W (strategyInputs h y i) (y i)

/-- Definitional unfolding of `feedbackOutputWeight`. -/
lemma feedbackOutputWeight_def (W : DiscreteChannel X Y) {n : ℕ}
    (h : FeedbackStrategy X Y n) (y : Fin n → Y) :
    feedbackOutputWeight W h y = ∏ i : Fin n, W (strategyInputs h y i) (y i) := rfl

private lemma sum_feedbackOutputWeight_aux [Fintype Y] (W : DiscreteChannel X Y) :
    ∀ (n : ℕ) (h : FeedbackStrategy X Y n),
      ∑ y : Fin n → Y, feedbackOutputWeight W h y = 1
  | 0, h => by
    simp [feedbackOutputWeight_def]
  | n + 1, h => by
    let hInit : FeedbackStrategy X Y n := fun i p ↦ h i.castSucc p
    let e : (Fin n → Y) × Y ≃ (Fin (n + 1) → Y) :=
      { toFun := fun px ↦ Fin.snoc px.1 px.2
        invFun := fun y ↦ (Fin.init y, y (Fin.last n))
        left_inv := fun ⟨p, x⟩ ↦ by
          ext <;> simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun y ↦ Fin.snoc_init_self y }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (p : Fin n → Y) (x : Y),
        feedbackOutputWeight W h (e (p, x)) =
          feedbackOutputWeight W hInit p * W (h (Fin.last n) p) x := fun p x ↦ by
      rw [feedbackOutputWeight_def, Fin.prod_univ_castSucc, feedbackOutputWeight_def]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hsnoc : e (p, x) i.castSucc = p i := by simp [e, Fin.snoc_castSucc]
        rw [hsnoc, strategyInputs_def, strategyInputs_def]
        refine congrArg (fun x₀ ↦ W x₀ (p i)) (congrArg (h i.castSucc) (funext fun j ↦ ?_))
        simpa [e] using Fin.snoc_castSucc (α := fun _ ↦ Y) x p ⟨j.1, j.2.trans i.isLt⟩
      · have hlast : e (p, x) (Fin.last n) = x := by simp [e, Fin.snoc_last]
        rw [hlast, strategyInputs_def]
        refine congrArg (fun x₀ ↦ W x₀ x) (congrArg (h (Fin.last n)) (funext fun j ↦ ?_))
        dsimp [e]; exact Fin.snoc_castSucc (α := fun _ ↦ Y) x p j
    simp_rw [hsplit, ← Finset.mul_sum]
    have hrow : ∀ p : Fin n → Y, ∑ x : Y, W (h (Fin.last n) p) x = 1 := fun p ↦ by
      have hts := (W (h (Fin.last n) p)).tsum_coe
      rwa [tsum_fintype] at hts
    simp_rw [hrow, mul_one]
    exact sum_feedbackOutputWeight_aux W n hInit

/-- Total probability mass of `feedbackOutputWeight W h` over `Fin n → Y` is `1`. -/
theorem sum_feedbackOutputWeight_eq_one [Fintype Y] (W : DiscreteChannel X Y)
    {n : ℕ} (h : FeedbackStrategy X Y n) :
    ∑ y : Fin n → Y, feedbackOutputWeight W h y = 1 :=
  sum_feedbackOutputWeight_aux W n h

/-- Induced probability mass function on channel outputs `Y^n` under adaptive strategy `h` and
memoryless channel `W`. -/
@[expose, nolint defsWithUnderscore]
def feedbackOutputPMF [Fintype Y] (W : DiscreteChannel X Y) {n : ℕ}
    (h : FeedbackStrategy X Y n) : PMF (Fin n → Y) :=
  PMF.ofFintype (feedbackOutputWeight W h) (sum_feedbackOutputWeight_eq_one W h)

/-- Definitional unfolding of `feedbackOutputPMF`. -/
lemma feedbackOutputPMF_def [Fintype Y] (W : DiscreteChannel X Y) {n : ℕ}
    (h : FeedbackStrategy X Y n) :
    feedbackOutputPMF W h =
      PMF.ofFintype (feedbackOutputWeight W h) (sum_feedbackOutputWeight_eq_one W h) := rfl

/-- Pointwise evaluation of `feedbackOutputPMF W h y`. -/
@[simp, grind =]
theorem feedbackOutputPMF_apply [Fintype Y] (W : DiscreteChannel X Y) {n : ℕ}
    (h : FeedbackStrategy X Y n) (y : Fin n → Y) :
    feedbackOutputPMF W h y = ∏ i : Fin n, W (strategyInputs h y i) (y i) := rfl

/-- Real-valued pointwise evaluation of `feedbackOutputPMF W h y`. -/
theorem toReal_feedbackOutputPMF_apply [Fintype Y] (W : DiscreteChannel X Y) {n : ℕ}
    (h : FeedbackStrategy X Y n) (y : Fin n → Y) :
    (feedbackOutputPMF W h y).toReal =
      ∏ i : Fin n, (W (strategyInputs h y i) (y i)).toReal := by
  rw [feedbackOutputPMF_apply, ENNReal.toReal_prod]

/-- For a constant strategy always feeding symbol `a`, `feedbackOutputPMF` coincides with the
i.i.d. product distribution `PMF.pi (fun _ ↦ W a)`. -/
theorem feedbackOutputPMF_const [Fintype Y] (W : DiscreteChannel X Y) (n : ℕ) (a : X) :
    feedbackOutputPMF W (fun (_ : Fin n) _ ↦ a) = PMF.pi (fun _ : Fin n ↦ W a) := by
  let h : FeedbackStrategy X Y n := fun _ _ ↦ a
  ext y
  change feedbackOutputPMF W h y = (PMF.pi fun _ : Fin n ↦ W a) y
  rw [feedbackOutputPMF_apply, PMF.pi_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [strategyInputs_def]

end FeedbackStrategies

/-! ### Deviation score processes and exceedance probabilities -/

section ScoreProcesses

variable {X Y : Type*}

/-- Prefix deviation score `s_k(y^k, h) = ∑_{l=1}^k 1{x_l = a} (1{y_l = b} - W(b|a))` for
`k ≤ n`. -/
@[expose, nolint defsWithUnderscore]
def prefixScore [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (h : FeedbackStrategy X Y n) {k : ℕ} (hk : k ≤ n) (y : Fin k → Y) : ℝ :=
  ∑ i : Fin k,
    if prefixInputs h hk y i = a then
      ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)
    else 0

/-- Definitional unfolding of `prefixScore`. -/
lemma prefixScore_def [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (h : FeedbackStrategy X Y n) {k : ℕ} (hk : k ≤ n) (y : Fin k → Y) :
    prefixScore W a b h hk y =
      ∑ i : Fin k,
        if prefixInputs h hk y i = a then
          ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)
        else 0 := rfl

/-- At `k = 0`, the prefix score vanishes. -/
@[simp, grind =]
theorem prefixScore_zero [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (h : FeedbackStrategy X Y n) (hk : 0 ≤ n) (y : Fin 0 → Y) :
    prefixScore W a b h hk y = 0 := by
  simp [prefixScore_def]

/-- One-step recurrence for `prefixScore` along a length-`(k+1)` prefix `y`. -/
theorem prefixScore_succ [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (h : FeedbackStrategy X Y n) {k : ℕ} (hk : k + 1 ≤ n)
    (y : Fin (k + 1) → Y) :
    prefixScore W a b h hk y =
      prefixScore W a b h (Nat.le_of_succ_le hk) (Fin.init y) +
        if h ⟨k, hk⟩ (Fin.init y) = a then
          ((if y (Fin.last k) = b then (1 : ℝ) else 0) - (W a b).toReal)
        else 0 := by
  rw [prefixScore_def, Fin.sum_univ_castSucc, prefixScore_def]
  rfl

/-- Full-blocklength deviation score `S_n(h, a, b)(y)` (`prefixScore` at `k = n`). -/
@[expose, nolint defsWithUnderscore]
def feedbackScore [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (h : FeedbackStrategy X Y n) (y : Fin n → Y) : ℝ :=
  prefixScore W a b h le_rfl y

/-- Definitional unfolding of `feedbackScore`. -/
lemma feedbackScore_def [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (h : FeedbackStrategy X Y n) (y : Fin n → Y) :
    feedbackScore W a b h y = prefixScore W a b h le_rfl y := rfl

/-- Sum representation of `feedbackScore` in terms of `strategyInputs`. -/
theorem feedbackScore_eq_sum [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (h : FeedbackStrategy X Y n) (y : Fin n → Y) :
    feedbackScore W a b h y =
      ∑ i : Fin n,
        if strategyInputs h y i = a then
          ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)
        else 0 := by
  rw [feedbackScore_def, prefixScore_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [strategyInputs_def, prefixInputs_def]

/-- Exact equivalence between `feedbackScore` and `n * (π_{X^n, Y^n}(a, b) - π_{X^n}(a) W(b|a))`
for `0 < n`. -/
theorem feedbackScore_eq_empType_sub [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (a : X) (b : Y) (h : FeedbackStrategy X Y n) (y : Fin n → Y) :
    feedbackScore W a b h y =
      (n : ℝ) *
        (jointEmpType (strategyInputs h y) y a b -
          empType (strategyInputs h y) a * (W a b).toReal) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [feedbackScore_eq_sum, jointEmpType_eq_div_sum_ite, empType_eq_div_sum_ite]
  have hrhs : (n : ℝ) *
      ((∑ i : Fin n, if strategyInputs h y i = a ∧ y i = b then (1 : ℝ) else 0) / (n : ℝ) -
        (∑ i : Fin n, if strategyInputs h y i = a then (1 : ℝ) else 0) / (n : ℝ) *
          (W a b).toReal) =
      ∑ i : Fin n,
        if strategyInputs h y i = a then
          ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)
        else 0 := by
    calc (n : ℝ) *
          ((∑ i : Fin n, if strategyInputs h y i = a ∧ y i = b then (1 : ℝ) else 0) / (n : ℝ) -
            (∑ i : Fin n, if strategyInputs h y i = a then (1 : ℝ) else 0) / (n : ℝ) *
              (W a b).toReal)
        = (∑ i : Fin n, if strategyInputs h y i = a ∧ y i = b then (1 : ℝ) else 0) -
            (∑ i : Fin n, if strategyInputs h y i = a then (1 : ℝ) else 0) * (W a b).toReal := by
          field_simp
      _ = ∑ i : Fin n, ((if strategyInputs h y i = a ∧ y i = b then (1 : ℝ) else 0) -
            (if strategyInputs h y i = a then (1 : ℝ) else 0) * (W a b).toReal) := by
          rw [Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ i : Fin n,
            if strategyInputs h y i = a then
              ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)
            else 0 := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hxa : strategyInputs h y i = a <;> by_cases hyb : y i = b <;> simp [hxa, hyb]
  exact hrhs.symm

/-- Probability `P(|S_n(h, a, b)| > n μ)` that the score of strategy `h` exceeds `n μ`. -/
@[expose, nolint defsWithUnderscore]
def feedbackExceedProb [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ)
    (h : FeedbackStrategy X Y n) : ℝ :=
  ∑ y : Fin n → Y, if |feedbackScore W a b h y| > (n : ℝ) * μ then
    (feedbackOutputPMF W h y).toReal else 0

/-- Definitional unfolding of `feedbackExceedProb`. -/
lemma feedbackExceedProb_def [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ) (h : FeedbackStrategy X Y n) :
    feedbackExceedProb W a b μ h =
      ∑ y : Fin n → Y, if |feedbackScore W a b h y| > (n : ℝ) * μ then
        (feedbackOutputPMF W h y).toReal else 0 := rfl

/-- Measure-theoretic formulation of `feedbackExceedProb` under `(feedbackOutputPMF W h).toMeasure`
when `0 < n`. -/
theorem feedbackExceedProb_eq_measureReal [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (a : X) (b : Y) (μ : ℝ) (h : FeedbackStrategy X Y n) :
    feedbackExceedProb W a b μ h =
      (feedbackOutputPMF W h).toMeasure.real
        {y : Fin n → Y |
          |jointEmpType (strategyInputs h y) y a b -
            empType (strategyInputs h y) a * (W a b).toReal| > μ} := by
  classical
  let S : Set (Fin n → Y) :=
    {y | |jointEmpType (strategyInputs h y) y a b -
      empType (strategyInputs h y) a * (W a b).toReal| > μ}
  let F : Finset (Fin n → Y) := Finset.univ.filter fun y ↦ y ∈ S
  have hS_fin : S = (F : Set (Fin n → Y)) := by ext y; simp [F]
  have hmeas_sum : (feedbackOutputPMF W h).toMeasure S =
      ∑ y ∈ F, (feedbackOutputPMF W h).toMeasure {y} := by
    rw [hS_fin, ← sum_measure_singleton]
  rw [Measure.real, hmeas_sum, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    Finset.sum_filter, feedbackExceedProb_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have heq_mem : y ∈ S ↔ |feedbackScore W a b h y| > (n : ℝ) * μ := by
    change _ > μ ↔ _ > (n : ℝ) * μ
    rw [feedbackScore_eq_empType_sub W hn a b h y, abs_mul,
      abs_of_pos (a := (n : ℝ)) (Nat.cast_pos.mpr hn), gt_iff_lt, gt_iff_lt,
      mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hn)]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  by_cases hy : |feedbackScore W a b h y| > (n : ℝ) * μ
  · simp [hy, heq_mem.mpr hy]
  · simp [hy, mt heq_mem.mp hy]

end ScoreProcesses

/-! ### Optimal strategy `h*` and ERRATA counterexample for strict `< nμ` -/

section OptimalStrategy

variable {X Y : Type*}

private def thresholdStrategyAux [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    (a a' : X) (b : Y) (cond : ℝ → Bool) :
    (k : ℕ) → (Fin k → Y) → X × ℝ
  | 0, _ => (if cond 0 then a else a', 0)
  | k + 1, y =>
    let yInit : Fin k → Y := Fin.init y
    let prev := thresholdStrategyAux W a a' b cond k yInit
    let sCurr := prev.2 +
      if prev.1 = a then ((if y (Fin.last k) = b then (1 : ℝ) else 0) - (W a b).toReal) else 0
    (if cond sCurr then a else a', sCurr)

private lemma thresholdStrategyAux_fst [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    (a a' : X) (b : Y) (cond : ℝ → Bool) :
    ∀ (k : ℕ) (y : Fin k → Y),
      (thresholdStrategyAux W a a' b cond k y).1 =
        if cond (thresholdStrategyAux W a a' b cond k y).2 then a else a'
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma thresholdStrategyAux_snd_eq_prefixScore [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) (a a' : X) (b : Y) (cond : ℝ → Bool) {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (y : Fin k → Y),
      (thresholdStrategyAux W a a' b cond k y).2 =
        prefixScore W a b (fun (i : Fin n) (p : Fin i.1 → Y) ↦
          (thresholdStrategyAux W a a' b cond i.1 p).1) hk y
  | 0, hk, y => (prefixScore_zero W a b _ hk y).symm
  | k + 1, hk, y => by
    rw [prefixScore_succ]
    change (thresholdStrategyAux W a a' b cond k (Fin.init y)).2 +
        (if (thresholdStrategyAux W a a' b cond k (Fin.init y)).1 = a then
          ((if y (Fin.last k) = b then (1 : ℝ) else 0) - (W a b).toReal) else 0) =
      prefixScore W a b (fun (i : Fin n) (p : Fin i.1 → Y) ↦
          (thresholdStrategyAux W a a' b cond i.1 p).1)
        (Nat.le_of_succ_le hk) (Fin.init y) +
        (if (thresholdStrategyAux W a a' b cond k (Fin.init y)).1 = a then
          ((if y (Fin.last k) = b then (1 : ℝ) else 0) - (W a b).toReal) else 0)
    rw [thresholdStrategyAux_snd_eq_prefixScore W a a' b cond k (Nat.le_of_succ_le hk)
      (Fin.init y)]

/-- Repaired maximizing feedback strategy `h*` from Section 2 (`|s_{k-1}| ≤ nμ`), feeding `a`
while the cumulative causal prefix score stays within `[-nμ, nμ]` and switching permanently to
`a' ≠ a` once `|s_{k-1}| > nμ`. -/
@[nolint defsWithUnderscore]
def optimalStrategy [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    (a a' : X) (b : Y) (μ : ℝ) (n : ℕ) : FeedbackStrategy X Y n :=
  fun k y ↦ (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ)) k.1 y).1

/-- Causal threshold characterization of `optimalStrategy` matching Eq. (7) with
non-strict `≤ nμ`. -/
theorem optimalStrategy_apply [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    (a a' : X) (b : Y) (μ : ℝ) (n : ℕ) (k : Fin n) (y : Fin k.1 → Y) :
    optimalStrategy W a a' b μ n k y =
      if |prefixScore W a b (optimalStrategy W a a' b μ n) k.isLt.le y| ≤ (n : ℝ) * μ
      then a else a' := by
  change (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ)) k.1 y).1 = _
  rw [thresholdStrategyAux_fst, thresholdStrategyAux_snd_eq_prefixScore W a a' b _ k.1 k.isLt.le y]
  simp only [decide_eq_true_eq]
  rfl

private lemma optimalStrategy_aux_dichotomy [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {a a' : X} (ha' : a' ≠ a) (b : Y) (μ : ℝ) (n : ℕ) :
    ∀ (k : ℕ) (y : Fin k → Y),
      let aux := thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ)) k y
      let U : (j : ℕ) → (hj : j ≤ k) → ℝ := fun j hj ↦
        ∑ i : Fin j, ((if y ⟨i.1, i.2.trans_le hj⟩ = b then (1 : ℝ) else 0) - (W a b).toReal)
      (∀ (j : ℕ) (hj : j ≤ k), |U j hj| ≤ (n : ℝ) * μ) →
        aux.1 = a ∧ aux.2 = U k le_rfl ∧
          ∀ (j : ℕ) (hj : j < k),
            (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ)) j
              (fun i ↦ y ⟨i.1, i.2.trans hj⟩)).1 = a
  | 0, y, hstay => by
    have h0 : |(0 : ℝ)| ≤ (n : ℝ) * μ := by simpa using hstay 0 le_rfl
    refine ⟨?_, rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    dsimp [thresholdStrategyAux]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (decide_eq_true_eq.mpr h0))
  | k + 1, y, hstay => by
    have hstayInit : ∀ (j : ℕ) (hj : j ≤ k),
        |∑ i : Fin j, ((if Fin.init y ⟨i.1, i.2.trans_le hj⟩ = b then (1 : ℝ) else 0) -
          (W a b).toReal)| ≤ (n : ℝ) * μ :=
      fun j hj ↦ hstay j (hj.trans (Nat.le_succ k))
    obtain ⟨h1, h2, h3⟩ := optimalStrategy_aux_dichotomy W ha' b μ n k (Fin.init y) hstayInit
    have hUk1 : (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ))
        (k + 1) y).2 =
        ∑ i : Fin (k + 1), ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal) := by
      change (thresholdStrategyAux W a a' b _ k (Fin.init y)).2 +
          (if (thresholdStrategyAux W a a' b _ k (Fin.init y)).1 = a then
            ((if y (Fin.last k) = b then (1 : ℝ) else 0) - (W a b).toReal) else 0) = _
      rw [h1, h2]
      simp only [↓reduceIte, Fin.sum_univ_castSucc]
      rfl
    have hk1_le : |∑ i : Fin (k + 1), ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)| ≤
        (n : ℝ) * μ := by simpa using hstay (k + 1) le_rfl
    refine ⟨?_, hUk1, fun j hj ↦ ?_⟩
    · rw [thresholdStrategyAux_fst, hUk1]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (decide_eq_true_eq.mpr hk1_le))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact h3 j hlt
      · exact h1

private lemma optimalStrategy_aux_exit [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {a a' : X} (ha' : a' ≠ a) (b : Y) (μ : ℝ) (n : ℕ) :
    ∀ (k : ℕ) (y : Fin k → Y),
      let aux := thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ)) k y
      let U : (j : ℕ) → (hj : j ≤ k) → ℝ := fun j hj ↦
        ∑ i : Fin j, ((if y ⟨i.1, i.2.trans_le hj⟩ = b then (1 : ℝ) else 0) - (W a b).toReal)
      (∃ (j : ℕ) (hj : j ≤ k), (n : ℝ) * μ < |U j hj|) →
        aux.1 = a' ∧ (n : ℝ) * μ < |aux.2|
  | 0, y, hex => by
    rcases hex with ⟨j, hj, hgt⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    have hgt0 : (n : ℝ) * μ < |(0 : ℝ)| := by simpa using hgt
    refine ⟨?_, by simpa [thresholdStrategyAux] using hgt0⟩
    dsimp [thresholdStrategyAux]
    exact ite_eq_right_iff.mpr fun hdec ↦ False.elim (not_le.mpr hgt0 (decide_eq_true_eq.mp hdec))
  | k + 1, y, hex => by
    by_cases hexInit : ∃ (j : ℕ) (hj : j ≤ k),
        (n : ℝ) * μ < |∑ i : Fin j, ((if Fin.init y ⟨i.1, i.2.trans_le hj⟩ = b then (1 : ℝ) else 0)
          - (W a b).toReal)|
    · obtain ⟨h1, h2⟩ := optimalStrategy_aux_exit W ha' b μ n k (Fin.init y) hexInit
      have hsnd :
          (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ)) (k + 1) y).2 =
          (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ)) k
            (Fin.init y)).2 := by
        change _ + (if (thresholdStrategyAux W a a' b _ k (Fin.init y)).1 = a then _ else 0) = _
        rw [h1, ite_eq_right_iff.mpr fun h ↦ False.elim (ha' h), add_zero]
      rw [thresholdStrategyAux_fst, hsnd]
      exact ⟨ite_eq_right_iff.mpr fun hdec ↦
        False.elim (not_le.mpr h2 (decide_eq_true_eq.mp hdec)), h2⟩
    · push Not at hexInit
      obtain ⟨h1, h2, _⟩ := optimalStrategy_aux_dichotomy W ha' b μ n k (Fin.init y) hexInit
      obtain ⟨j, hj, hgt⟩ := hex
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · have hgt' : (n : ℝ) * μ < |∑ i : Fin j,
            ((if Fin.init y ⟨i.1, i.2.trans_le (Nat.lt_succ_iff.mp hlt)⟩ = b then (1 : ℝ) else 0) -
              (W a b).toReal)| := hgt
        exact False.elim (not_le.mpr hgt' (hexInit j (Nat.lt_succ_iff.mp hlt)))
      · have hsnd : (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| ≤ (n : ℝ) * μ))
            (k + 1) y).2 =
            ∑ i : Fin (k + 1), ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal) := by
          change (thresholdStrategyAux W a a' b _ k (Fin.init y)).2 +
              (if (thresholdStrategyAux W a a' b _ k (Fin.init y)).1 = a then _ else 0) = _
          rw [h1, h2]
          simp only [↓reduceIte, Fin.sum_univ_castSucc]
          rfl
        have hgt' : (n : ℝ) * μ < |∑ i : Fin (k + 1),
            ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)| := by simpa using hgt
        rw [thresholdStrategyAux_fst, hsnd]
        exact ⟨ite_eq_right_iff.mpr fun hdec ↦
          False.elim (not_le.mpr hgt' (decide_eq_true_eq.mp hdec)), hgt'⟩

/-- When `optimalStrategy` has stayed at `a` on steps `0, ..., k - 1`, its `prefixScore` at
step `k` equals `∑ i : Fin k, (1{y_i = b} - W(b|a))`. -/
theorem prefixScore_optimalStrategy_of_all_le [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {a a' : X} (ha' : a' ≠ a) (b : Y) (μ : ℝ) {n : ℕ} {k : ℕ}
    (hk : k ≤ n) (y : Fin k → Y)
    (hstay : ∀ (j : ℕ) (hj : j ≤ k),
      |∑ i : Fin j, ((if y ⟨i.1, i.2.trans_le hj⟩ = b then (1 : ℝ) else 0) -
        (W a b).toReal)| ≤ (n : ℝ) * μ) :
    (∀ j : Fin k, prefixInputs (optimalStrategy W a a' b μ n) hk y j = a) ∧
      prefixScore W a b (optimalStrategy W a a' b μ n) hk y =
        ∑ i : Fin k, ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal) := by
  obtain ⟨_, h2, h3⟩ := optimalStrategy_aux_dichotomy W ha' b μ n k y hstay
  refine ⟨fun j ↦ ?_, ?_⟩
  · simpa [prefixInputs_def, optimalStrategy] using h3 j.1 j.isLt
  · change prefixScore W a b (fun i p ↦ (thresholdStrategyAux W a a' b _ i.1 p).1) hk y = _
    rw [← thresholdStrategyAux_snd_eq_prefixScore W a a' b _ k hk y, h2]

/-- Exact threshold characterization of `feedbackScore` under `optimalStrategy` (`a' ≠ a`):
`|S_n(h*, a, b)| > nμ` iff some prefix sum `|∑_{i < k} (1{y_i = b} - W(b|a))|` exceeds `nμ`. -/
theorem feedbackScore_optimalStrategy_exceed_iff [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {a a' : X} (ha' : a' ≠ a) (b : Y) (μ : ℝ) (n : ℕ)
    (y : Fin n → Y) :
    |feedbackScore W a b (optimalStrategy W a a' b μ n) y| > (n : ℝ) * μ ↔
      ∃ (k : ℕ) (hk : k ≤ n),
        |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
          (W a b).toReal)| > (n : ℝ) * μ := by
  rw [feedbackScore_def]
  change |prefixScore W a b (fun i p ↦ (thresholdStrategyAux W a a' b _ i.1 p).1) le_rfl y| >
      (n : ℝ) * μ ↔ _
  rw [← thresholdStrategyAux_snd_eq_prefixScore W a a' b _ n le_rfl y]
  constructor
  · intro hgt
    by_contra hno
    push Not at hno
    obtain ⟨_, h2, _⟩ := optimalStrategy_aux_dichotomy W ha' b μ n n y hno
    rw [h2] at hgt
    exact absurd (hno n le_rfl) (not_le.mpr hgt)
  · intro hex
    exact (optimalStrategy_aux_exit W ha' b μ n n y hex).2

/-- Literal strict-inequality strategy (`|s_{k-1}| < nμ`) written in `main.tex:202`, Eq. (7). -/
@[nolint defsWithUnderscore]
def strictThresholdStrategy [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    (a a' : X) (b : Y) (μ : ℝ) (n : ℕ) : FeedbackStrategy X Y n :=
  fun k y ↦ (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| < (n : ℝ) * μ)) k.1 y).1

/-- Causal threshold characterization of `strictThresholdStrategy`. -/
theorem strictThresholdStrategy_apply [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    (a a' : X) (b : Y) (μ : ℝ) (n : ℕ) (k : Fin n) (y : Fin k.1 → Y) :
    strictThresholdStrategy W a a' b μ n k y =
      if |prefixScore W a b (strictThresholdStrategy W a a' b μ n) k.isLt.le y| < (n : ℝ) * μ
      then a else a' := by
  change (thresholdStrategyAux W a a' b (fun s ↦ decide (|s| < (n : ℝ) * μ)) k.1 y).1 = _
  rw [thresholdStrategyAux_fst, thresholdStrategyAux_snd_eq_prefixScore W a a' b _ k.1 k.isLt.le y]
  simp only [decide_eq_true_eq]
  rfl

/-- **Discrepancy counterexample (`main.tex:202`, Eq. (7))**: with strict threshold
`< nμ`, on `X = Bool`, `Y = Bool`, `W = BSC(1/2)`, `n = 2`, `μ = 1/4`, `a = true`, `a' = false`,
`b = true`, `strictThresholdStrategy` achieves `feedbackExceedProb = 0`, strictly below the
constant strategy `fun _ _ ↦ true` which achieves `1/2`. -/
theorem strictThresholdStrategy_not_maximizer :
    let W := binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num)
    let hStrict := strictThresholdStrategy W true false true (1 / 4) 2
    let hConst : FeedbackStrategy Bool Bool 2 := fun _ _ ↦ true
    feedbackExceedProb W true true (1 / 4) hStrict = 0 ∧
      feedbackExceedProb W true true (1 / 4) hConst = 1 / 2 ∧
      feedbackExceedProb W true true (1 / 4) hStrict <
        feedbackExceedProb W true true (1 / 4) hConst := by
  intro W hStrict hConst
  have hW_true : (W true true).toReal = 1 / 2 := by
    rw [toReal_binarySymmetricChannel_apply]; simp only [↓reduceIte]; norm_num
  have hW_false : (W true false).toReal = 1 / 2 := by
    rw [toReal_binarySymmetricChannel_apply]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hstrict0 : hStrict 0 = fun _ ↦ true := by
    funext p
    dsimp [hStrict, strictThresholdStrategy, thresholdStrategyAux]
    norm_num
  have hstrict1 : ∀ (y : Fin 2 → Bool), strategyInputs hStrict y 1 = false := fun y ↦ by
    rw [strategyInputs_def]
    dsimp [hStrict, strictThresholdStrategy, thresholdStrategyAux]
    simp only [decide_eq_true_eq]
    have h0 : |(0 : ℝ)| < (2 : ℝ) * (1 / 4) := by norm_num
    simp only [h0, ↓reduceIte, zero_add, hW_true]
    by_cases hy0 : y 0 = true
    · simp [hy0]
      norm_num
    · simp [hy0]
      norm_num
  have hstrict_prob : feedbackExceedProb W true true (1 / 4) hStrict = 0 := by
    rw [feedbackExceedProb_def]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hscore : |feedbackScore W true true hStrict y| = 1 / 2 := by
      rw [feedbackScore_eq_sum, Fin.sum_univ_two]
      have hx0 : strategyInputs hStrict y 0 = true := by
        rw [strategyInputs_def, hstrict0]
      have hx1 : strategyInputs hStrict y 1 ≠ true := by
        rw [hstrict1 y]; decide
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx0),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hx1 h), add_zero, hW_true]
      cases y 0 <;> simp
      norm_num
    rw [ite_eq_right_iff.mpr]
    intro hgt
    rw [hscore] at hgt
    norm_num at hgt
  have hconst_prob : feedbackExceedProb W true true (1 / 4) hConst = 1 / 2 := by
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun y ↦ (y 0, y 1)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun y ↦ by ext i; fin_cases i <;> rfl }
    rw [feedbackExceedProb_def, ← e.sum_comp, Fintype.sum_prod_type]
    have hval : ∀ a b : Bool,
        feedbackScore W true true hConst (e (a, b)) =
          ((if a = true then (1 : ℝ) else 0) - 1 / 2) +
            ((if b = true then (1 : ℝ) else 0) - 1 / 2) := fun a b ↦ by
      rw [feedbackScore_eq_sum, Fin.sum_univ_two]
      have h0 : strategyInputs hConst (e (a, b)) 0 = true := rfl
      have h1 : strategyInputs hConst (e (a, b)) 1 = true := rfl
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h0),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h h1), hW_true]
      simp [e]
    have hpmf : ∀ a b : Bool,
        (feedbackOutputPMF W hConst (e (a, b))).toReal = 1 / 4 := fun a b ↦ by
      rw [toReal_feedbackOutputPMF_apply, Fin.prod_univ_two]
      have h0 : strategyInputs hConst (e (a, b)) 0 = true := rfl
      have h1 : strategyInputs hConst (e (a, b)) 1 = true := rfl
      rw [h0, h1]
      cases a <;> cases b <;> simp [e, hW_true, hW_false] <;> norm_num
    simp only [Fintype.sum_bool, hval, hpmf]
    norm_num
  refine ⟨hstrict_prob, hconst_prob, ?_⟩
  linarith

end OptimalStrategy

end Papers.arxiv_2507_16384

end
