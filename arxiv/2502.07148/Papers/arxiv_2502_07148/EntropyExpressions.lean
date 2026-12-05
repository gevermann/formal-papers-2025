module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan A Bergstra, John V Tucker, "Expressing
   entropy and cross-entropy in expansions of common meadows", arXiv:2502.07148 (v1),
   https://arxiv.org/abs/2502.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2502_07148.CommonMeadow

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information Measures in Expansions of Common Meadows

Formalizes base-2 discrete Shannon entropy, cross-entropy, Kullback–Leibler divergence, and
Jensen–Shannon divergence on probability mass functions over finite sample spaces, together with
their algebraic expressions in the expanded common meadow $\mathbb{R}_{\bot,\log_2,\leftmult}$,
sequential expected values, and comparison with Suppes–Ono totalized arithmetic.

## Main declarations

- `shannonEntropyLog2`, `crossEntropyLog2`, `klDivLog2`: real-valued base-2 discrete Shannon
  entropy, cross-entropy, and Kullback–Leibler divergence on `PMF V`, bridged to
  `pmfShannonEntropyReal`, `pmfCrossEntropy`, and `klDiv`.
- `pmfProbMeadow`, `meadowEntropyInv`, `meadowEntropyNeg`, `meadowCrossEntropyInv`,
  `meadowCrossEntropyNeg`: common meadow expressions for Shannon entropy and cross-entropy using
  left-sequential multiplication `⋉` and `meadowLog2`.
- `meadowEntropyInv_eq_ofVal`, `meadowEntropyNeg_eq_ofVal`,
  `meadowEntropyInv_eq_meadowEntropyNeg`, `meadowCrossEntropyInv_eq_bot_iff`,
  `meadowCrossEntropyInv_eq_ofVal_of_subset`, `meadowCrossEntropyInv_eq_meadowCrossEntropyNeg`:
  evaluation and equivalence identities for meadow entropy and cross-entropy.
- `crossEntropy_eq_bot_of_half_zero`, `exists_bool_crossEntropy_eq_bot`: peripheral value $\bot$
  arising in cross-entropy when an event has positive probability under $p$ and zero probability
  under $q$.
- `seqExpectedValue`, `seqExpectedValue_eq_bot_iff`, `seqExpectedValue_ne_bot_iff`: sequential
  expected value $\overline{E}_p^V(F)$ in $\mathbb{R}_{\bot,\log_2,\leftmult}$.
- `meadowKLDiv`, `meadowJSDiv`, `meadowJSDiv_ne_bot`, `meadowJSDiv_eq_ofVal_jensenShannonDiv`:
  common meadow Kullback–Leibler and Jensen–Shannon divergences, showing that Jensen–Shannon
  divergence never evaluates to $\bot$.
- `suppesOnoDiv`, `suppesOnoLog2`, `suppesOnoEntropy_eq_shannonEntropyLog2`,
  `suppesOnoCrossEntropy_fails_distinguish_zero`: comparison with Suppes–Ono totalized division
  and logarithm.

## Source correspondence

In `main.tex` (`arXiv:2502.07148v1`):
- Section 3.3 (`\label{conditionals}`): `pmfProbMeadow`, `meadowEntropyInv`, `meadowEntropyNeg`,
  `meadowCrossEntropyInv`, `meadowCrossEntropyNeg`, Proposition 3.1
  (`meadowEntropyInv_eq_ofVal`, `meadowEntropyNeg_eq_ofVal`,
  `meadowEntropyInv_eq_meadowEntropyNeg`, `meadowCrossEntropyInv_eq_bot_iff`,
  `meadowCrossEntropyInv_eq_ofVal_of_subset`, `meadowCrossEntropyInv_eq_meadowCrossEntropyNeg`),
  Example 3.2 (`\label{example2}`, `crossEntropy_eq_bot_of_half_zero`,
  `exists_bool_crossEntropy_eq_bot`), and sequential expected value (`seqExpectedValue`,
  `seqExpectedValue_eq_bot_iff`, `seqExpectedValue_ne_bot_iff`).
- Section 6.1: `meadowKLDiv`, `meadowKLDiv_eq_bot_iff`, `meadowKLDiv_eq_ofVal_of_subset`,
  `meadowJSDiv`, `meadowJSDiv_ne_bot`, `meadowJSDiv_eq_ofVal_jensenShannonDiv`.
- Section 8.2: `suppesOnoDiv`, `suppesOnoLog2`, `suppesOnoEntropy_eq_shannonEntropyLog2`,
  `suppesOnoCrossEntropy_fails_distinguish_zero`, `suppesOnoCrossEntropy_finThree_half`.
-/

@[expose] public section

namespace Papers.arxiv_2502_07148

open scoped BigOperators ENNReal NNReal CommonMeadow
open PMF InformationTheory MeasureTheory

section RealBase2Measures

variable {V : Type*}

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log 2 ≠ 0 :=
  log_two_pos.ne'

/-- Base-2 discrete Shannon entropy $H_2(p) = \sum_{x \in V} -p(x) \log_2 p(x)$ of a probability
mass function $p$ on a finite type $V$. -/
noncomputable def shannonEntropyLog2 [Fintype V] (p : PMF V) : ℝ :=
  ∑ x : V, -(p x).toReal * Real.logb 2 (p x).toReal

/-- Definitional unfolding of `shannonEntropyLog2`. -/
lemma shannonEntropyLog2_def [Fintype V] (p : PMF V) :
    shannonEntropyLog2 p = ∑ x : V, -(p x).toReal * Real.logb 2 (p x).toReal := rfl

/-- Base-2 discrete Shannon entropy equals natural-base real Shannon entropy divided by
$\log 2$. -/
theorem shannonEntropyLog2_eq_pmfShannonEntropyReal_div_log_two [Fintype V] (p : PMF V) :
    shannonEntropyLog2 p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [shannonEntropyLog2_def, pmfShannonEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.logb, Real.negMulLog]
  ring

/-- Base-2 discrete Shannon entropy of a probability mass function on a finite type is
nonnegative. -/
theorem shannonEntropyLog2_nonneg [Fintype V] (p : PMF V) : 0 ≤ shannonEntropyLog2 p := by
  rw [shannonEntropyLog2_eq_pmfShannonEntropyReal_div_log_two]
  exact div_nonneg (pmfShannonEntropyReal_nonneg p) log_two_pos.le

/-- Base-2 discrete cross-entropy $H_{\times,2}(p, q) = \sum_{x \in V} -p(x) \log_2 q(x)$ of
$p$ relative to $q$ on a finite type $V$. -/
noncomputable def crossEntropyLog2 [Fintype V] (p q : PMF V) : ℝ :=
  ∑ x : V, -(p x).toReal * Real.logb 2 (q x).toReal

/-- Definitional unfolding of `crossEntropyLog2`. -/
lemma crossEntropyLog2_def [Fintype V] (p q : PMF V) :
    crossEntropyLog2 p q = ∑ x : V, -(p x).toReal * Real.logb 2 (q x).toReal := rfl

/-- Base-2 discrete cross-entropy is nonnegative. -/
theorem crossEntropyLog2_nonneg [Fintype V] (p q : PMF V) : 0 ≤ crossEntropyLog2 p q := by
  refine Finset.sum_nonneg fun x _ ↦ ?_
  have hlog : Real.logb 2 (q x).toReal ≤ 0 :=
    Real.logb_nonpos (by norm_num) ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x))
  nlinarith [ENNReal.toReal_nonneg (a := p x)]

/-- When `p.support ⊆ q.support`, scaling base-2 cross-entropy by $\log 2$ and embedding into
$\mathbb{R}_{\ge 0\infty}$ recovers `pmfCrossEntropy p q`. -/
theorem ofReal_crossEntropyLog2_mul_log_two [Fintype V] {p q : PMF V}
    (hsub : p.support ⊆ q.support) :
    ENNReal.ofReal (crossEntropyLog2 p q * Real.log 2) = pmfCrossEntropy p q := by
  rw [pmfCrossEntropy_fintype hsub]
  congr 1
  rw [crossEntropyLog2_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.logb]
  have h2 : Real.log 2 ≠ 0 := log_two_ne_zero
  field_simp

/-- Base-2 discrete Kullback–Leibler divergence
$D_{\mathrm{KL},2}(p \Vert q) = \sum_{x \in V} p(x) \log_2 (p(x) / q(x))$ on a finite type $V$. -/
noncomputable def klDivLog2 [Fintype V] (p q : PMF V) : ℝ :=
  ∑ x : V, (p x).toReal * Real.logb 2 ((p x).toReal / (q x).toReal)

/-- Definitional unfolding of `klDivLog2`. -/
lemma klDivLog2_def [Fintype V] (p q : PMF V) :
    klDivLog2 p q = ∑ x : V, (p x).toReal * Real.logb 2 ((p x).toReal / (q x).toReal) := rfl

/-- When `p.support ⊆ q.support`, base-2 KL divergence equals
`(klDiv p.toMeasure q.toMeasure).toReal` divided by $\log 2$ on any measurable singleton space. -/
theorem klDivLog2_eq_toReal_klDiv_div_log_two [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {p q : PMF V} (hsub : p.support ⊆ q.support) :
    klDivLog2 p q = (klDiv p.toMeasure q.toMeasure).toReal / Real.log 2 := by
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p q
  rw [pmfCrossEntropy_fintype hsub, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
  have hkl_ne_top : klDiv p.toMeasure q.toMeasure ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hce
    exact ENNReal.ofReal_ne_top hce
  have hce_real := congrArg ENNReal.toReal hce
  rw [ENNReal.toReal_ofReal (by
      have h := crossEntropyLog2_nonneg p q
      have hmul : crossEntropyLog2 p q * Real.log 2 =
          ∑ x : V, -(p x).toReal * Real.log (q x).toReal := by
        rw [crossEntropyLog2_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Real.logb]
        have h2 : Real.log 2 ≠ 0 := log_two_ne_zero
        field_simp
      rw [← hmul]
      exact mul_nonneg h log_two_pos.le),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hkl_ne_top,
    ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg p)] at hce_real
  rw [eq_div_iff log_two_ne_zero, klDivLog2_def, Finset.sum_mul]
  have hsum :
      (∑ x : V, (p x).toReal * Real.logb 2 ((p x).toReal / (q x).toReal) * Real.log 2) =
        (∑ x : V, -(p x).toReal * Real.log (q x).toReal) - pmfShannonEntropyReal p := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.logb]
    have h2 : Real.log 2 ≠ 0 := log_two_ne_zero
    have hmul :
        (p x).toReal * (Real.log ((p x).toReal / (q x).toReal) / Real.log 2) * Real.log 2 =
          (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
      field_simp
    rw [hmul, Real.negMulLog]
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
      have hp_ne : (p x).toReal ≠ 0 := (ENNReal.toReal_pos hpx (p.apply_ne_top x)).ne'
      have hq_ne : (q x).toReal ≠ 0 := (ENNReal.toReal_pos hqx (q.apply_ne_top x)).ne'
      rw [Real.log_div hp_ne hq_ne]
      ring
  linarith

/-- Measurable-space-free base-2 KL divergence identity using the discrete measurable space `⊤`. -/
theorem klDivLog2_eq_toReal_klDiv_top_div_log_two [Fintype V] {p q : PMF V}
    (hsub : p.support ⊆ q.support) :
    klDivLog2 p q =
      (@klDiv V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q)).toReal / Real.log 2 :=
  @klDivLog2_eq_toReal_klDiv_div_log_two V _ ⊤
    (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) p q hsub

end RealBase2Measures

section MeadowSumsAndProbabilities

variable {V : Type*}

private lemma add_eq_bot_iff {K : Type*} [Add K] (a b : CommonMeadow K) :
    a + b = CommonMeadow.bot ↔ a = CommonMeadow.bot ∨ b = CommonMeadow.bot := by
  rcases a with _ | x <;> rcases b with _ | y <;>
    simp [CommonMeadow.none_eq_bot, CommonMeadow.some_eq_ofVal]

private lemma sum_commonMeadow_eq_bot_iff {α K : Type*} [Field K]
    (s : Finset α) (f : α → CommonMeadow K) :
    (∑ x ∈ s, f x) = CommonMeadow.bot ↔ ∃ x ∈ s, f x = CommonMeadow.bot := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_eq_bot_iff, ih]
    simp

private lemma sum_ofVal {α K : Type*} [Field K] (s : Finset α) (g : α → K) :
    (∑ x ∈ s, CommonMeadow.ofVal (g x)) = CommonMeadow.ofVal (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, CommonMeadow.add_ofVal]

/-- Embed the real probability mass $(p(x))_{\mathbb{R}}$ into the common meadow
$\mathbb{R}_\bot$. -/
noncomputable def pmfProbMeadow (p : PMF V) (x : V) : CommonMeadow ℝ :=
  CommonMeadow.ofVal (p x).toReal

/-- Definitional unfolding of `pmfProbMeadow`. -/
lemma pmfProbMeadow_def (p : PMF V) (x : V) :
    pmfProbMeadow p x = CommonMeadow.ofVal (p x).toReal := rfl

@[simp]
lemma pmfProbMeadow_ne_bot (p : PMF V) (x : V) :
    pmfProbMeadow p x ≠ CommonMeadow.bot :=
  CommonMeadow.ofVal_ne_bot _

lemma pmfProbMeadow_eq_zero_iff (p : PMF V) (x : V) :
    pmfProbMeadow p x = 0 ↔ p x = 0 := by
  rw [pmfProbMeadow_def, CommonMeadow.ofVal_eq_zero_iff, ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (p.apply_ne_top x), fun h ↦ Or.inl h⟩

private lemma pmf_toReal_pos_of_ne_zero {p : PMF V} {x : V} (hx : p x ≠ 0) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos hx (p.apply_ne_top x)

end MeadowSumsAndProbabilities

section MeadowEntropyAndCrossEntropy

variable {V : Type*}

/-- Shannon entropy of $p$ expressed in $\mathbb{R}_{\bot,\log_2,\leftmult}$ via reciprocal
probabilities: $H(p) = \sum_{x \in V} p(x) \leftmult \log_2(1 / p(x))$. -/
noncomputable def meadowEntropyInv [Fintype V] (p : PMF V) : CommonMeadow ℝ :=
  ∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (1 / pmfProbMeadow p x)

/-- Definitional unfolding of `meadowEntropyInv`. -/
lemma meadowEntropyInv_def [Fintype V] (p : PMF V) :
    meadowEntropyInv p =
      ∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (1 / pmfProbMeadow p x) := rfl

/-- Shannon entropy of $p$ expressed in $\mathbb{R}_{\bot,\log_2,\leftmult}$ via negated
logarithms: $H(p) = -\sum_{x \in V} p(x) \leftmult \log_2 p(x)$. -/
noncomputable def meadowEntropyNeg [Fintype V] (p : PMF V) : CommonMeadow ℝ :=
  -(∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow p x))

/-- Definitional unfolding of `meadowEntropyNeg`. -/
lemma meadowEntropyNeg_def [Fintype V] (p : PMF V) :
    meadowEntropyNeg p =
      -(∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow p x)) := rfl

/-- Cross-entropy of $p$ relative to $q$ expressed in $\mathbb{R}_{\bot,\log_2,\leftmult}$ via
reciprocal probabilities: $H(p, q) = \sum_{x \in V} p(x) \leftmult \log_2(1 / q(x))$. -/
noncomputable def meadowCrossEntropyInv [Fintype V] (p q : PMF V) : CommonMeadow ℝ :=
  ∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (1 / pmfProbMeadow q x)

/-- Definitional unfolding of `meadowCrossEntropyInv`. -/
lemma meadowCrossEntropyInv_def [Fintype V] (p q : PMF V) :
    meadowCrossEntropyInv p q =
      ∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (1 / pmfProbMeadow q x) := rfl

/-- Cross-entropy of $p$ relative to $q$ expressed in $\mathbb{R}_{\bot,\log_2,\leftmult}$ via
negated logarithms: $H(p, q) = -\sum_{x \in V} p(x) \leftmult \log_2 q(x)$. -/
noncomputable def meadowCrossEntropyNeg [Fintype V] (p q : PMF V) : CommonMeadow ℝ :=
  -(∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow q x))

/-- Definitional unfolding of `meadowCrossEntropyNeg`. -/
lemma meadowCrossEntropyNeg_def [Fintype V] (p q : PMF V) :
    meadowCrossEntropyNeg p q =
      -(∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow q x)) := rfl

private lemma crossEntropyInv_term_eq_ofVal {p q : PMF V}
    (hsub : p.support ⊆ q.support) (x : V) :
    pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (1 / pmfProbMeadow q x) =
      CommonMeadow.ofVal (-(p x).toReal * Real.logb 2 (q x).toReal) := by
  by_cases hpx : p x = 0
  · have hp0 : pmfProbMeadow p x = 0 := (pmfProbMeadow_eq_zero_iff p x).2 hpx
    simp [hp0, hpx]
  · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
    have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
    have hq_pos : 0 < (q x).toReal := pmf_toReal_pos_of_ne_zero hqx
    have hinv_pos : 0 < 1 / (q x).toReal := one_div_pos.mpr hq_pos
    rw [pmfProbMeadow_def, pmfProbMeadow_def, CommonMeadow.one_eq_ofVal,
      CommonMeadow.div_ofVal_of_ne_zero 1 hq_pos.ne',
      CommonMeadow.meadowLog2_ofVal_of_pos hinv_pos,
      CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne', CommonMeadow.mul_ofVal,
      one_div, Real.logb_inv]
    ring_nf

private lemma crossEntropyNeg_term_eq_ofVal {p q : PMF V}
    (hsub : p.support ⊆ q.support) (x : V) :
    pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow q x) =
      CommonMeadow.ofVal ((p x).toReal * Real.logb 2 (q x).toReal) := by
  by_cases hpx : p x = 0
  · have hp0 : pmfProbMeadow p x = 0 := (pmfProbMeadow_eq_zero_iff p x).2 hpx
    simp [hp0, hpx]
  · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
    have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
    have hq_pos : 0 < (q x).toReal := pmf_toReal_pos_of_ne_zero hqx
    rw [pmfProbMeadow_def, pmfProbMeadow_def,
      CommonMeadow.meadowLog2_ofVal_of_pos hq_pos,
      CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne', CommonMeadow.mul_ofVal]

/-- The reciprocal-probability meadow expression for Shannon entropy always evaluates to the
embedded base-2 Shannon entropy. -/
theorem meadowEntropyInv_eq_ofVal [Fintype V] (p : PMF V) :
    meadowEntropyInv p = CommonMeadow.ofVal (shannonEntropyLog2 p) := by
  rw [meadowEntropyInv_def, shannonEntropyLog2_def, ← sum_ofVal]
  exact Finset.sum_congr rfl fun x _ ↦ crossEntropyInv_term_eq_ofVal (Set.Subset.refl _) x

/-- The negated-logarithm meadow expression for Shannon entropy always evaluates to the embedded
base-2 Shannon entropy. -/
theorem meadowEntropyNeg_eq_ofVal [Fintype V] (p : PMF V) :
    meadowEntropyNeg p = CommonMeadow.ofVal (shannonEntropyLog2 p) := by
  rw [meadowEntropyNeg_def, shannonEntropyLog2_def]
  have hsum : (∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow p x)) =
      CommonMeadow.ofVal (∑ x : V, (p x).toReal * Real.logb 2 (p x).toReal) := by
    rw [← sum_ofVal]
    exact Finset.sum_congr rfl fun x _ ↦ crossEntropyNeg_term_eq_ofVal (Set.Subset.refl _) x
  rw [hsum, CommonMeadow.neg_ofVal, ← Finset.sum_neg_distrib]
  refine congrArg CommonMeadow.ofVal (Finset.sum_congr rfl fun x _ ↦ ?_)
  ring

/-- The two common meadow expressions for Shannon entropy coincide for every probability mass
function. -/
theorem meadowEntropyInv_eq_meadowEntropyNeg [Fintype V] (p : PMF V) :
    meadowEntropyInv p = meadowEntropyNeg p := by
  rw [meadowEntropyInv_eq_ofVal, meadowEntropyNeg_eq_ofVal]

private lemma crossEntropyInv_term_eq_bot_iff (p q : PMF V) (x : V) :
    pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (1 / pmfProbMeadow q x) = CommonMeadow.bot ↔
      p x ≠ 0 ∧ q x = 0 := by
  by_cases hpx : p x = 0
  · have hp0 : pmfProbMeadow p x = 0 := (pmfProbMeadow_eq_zero_iff p x).2 hpx
    simp [hp0, hpx]
  · have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
    by_cases hqx : q x = 0
    · simp [pmfProbMeadow_def, hp_pos.ne', hpx, hqx]
    · have hq_pos : 0 < (q x).toReal := pmf_toReal_pos_of_ne_zero hqx
      have hinv_pos : 0 < 1 / (q x).toReal := one_div_pos.mpr hq_pos
      rw [pmfProbMeadow_def, pmfProbMeadow_def, CommonMeadow.one_eq_ofVal,
        CommonMeadow.div_ofVal_of_ne_zero 1 hq_pos.ne',
        CommonMeadow.meadowLog2_ofVal_of_pos hinv_pos,
        CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne', CommonMeadow.mul_ofVal]
      simp [hqx]

private lemma crossEntropyNeg_term_eq_bot_iff (p q : PMF V) (x : V) :
    pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow q x) = CommonMeadow.bot ↔
      p x ≠ 0 ∧ q x = 0 := by
  by_cases hpx : p x = 0
  · have hp0 : pmfProbMeadow p x = 0 := (pmfProbMeadow_eq_zero_iff p x).2 hpx
    simp [hp0, hpx]
  · have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
    by_cases hqx : q x = 0
    · simp [pmfProbMeadow_def, hp_pos.ne', hpx, hqx]
    · have hq_pos : 0 < (q x).toReal := pmf_toReal_pos_of_ne_zero hqx
      rw [pmfProbMeadow_def, pmfProbMeadow_def,
        CommonMeadow.meadowLog2_ofVal_of_pos hq_pos,
        CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne', CommonMeadow.mul_ofVal]
      simp [hqx]

/-- Cross-entropy in $\mathbb{R}_{\bot,\log_2,\leftmult}$ equals $\bot$ if and only if
$\mathrm{supp}(p) \not\subseteq \mathrm{supp}(q)$. -/
theorem meadowCrossEntropyInv_eq_bot_iff [Fintype V] (p q : PMF V) :
    meadowCrossEntropyInv p q = CommonMeadow.bot ↔ ¬ (p.support ⊆ q.support) := by
  rw [meadowCrossEntropyInv_def, sum_commonMeadow_eq_bot_iff, Set.not_subset]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, _, hx⟩
    obtain ⟨hpx, hqx⟩ := (crossEntropyInv_term_eq_bot_iff p q x).1 hx
    exact ⟨x, (p.mem_support_iff x).2 hpx, by simp [PMF.mem_support_iff, hqx]⟩
  · rintro ⟨x, hxp, hxq⟩
    refine ⟨x, Finset.mem_univ x, (crossEntropyInv_term_eq_bot_iff p q x).2 ⟨?_, ?_⟩⟩
    · exact (p.mem_support_iff x).1 hxp
    · by_contra hne
      exact hxq ((q.mem_support_iff x).2 hne)

/-- When $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, meadow cross-entropy evaluates to the
embedded base-2 cross-entropy. -/
theorem meadowCrossEntropyInv_eq_ofVal_of_subset [Fintype V] {p q : PMF V}
    (hsub : p.support ⊆ q.support) :
    meadowCrossEntropyInv p q = CommonMeadow.ofVal (crossEntropyLog2 p q) := by
  rw [meadowCrossEntropyInv_def, crossEntropyLog2_def, ← sum_ofVal]
  exact Finset.sum_congr rfl fun x _ ↦ crossEntropyInv_term_eq_ofVal hsub x

/-- The reciprocal-probability and negated-logarithm meadow expressions for cross-entropy agree
unconditionally for all probability mass functions $p$ and $q$. -/
theorem meadowCrossEntropyInv_eq_meadowCrossEntropyNeg [Fintype V] (p q : PMF V) :
    meadowCrossEntropyInv p q = meadowCrossEntropyNeg p q := by
  by_cases hsub : p.support ⊆ q.support
  · rw [meadowCrossEntropyInv_eq_ofVal_of_subset hsub, meadowCrossEntropyNeg_def,
      crossEntropyLog2_def]
    have hsum : (∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow q x)) =
        CommonMeadow.ofVal (∑ x : V, (p x).toReal * Real.logb 2 (q x).toReal) := by
      rw [← sum_ofVal]
      exact Finset.sum_congr rfl fun x _ ↦ crossEntropyNeg_term_eq_ofVal hsub x
    rw [hsum, CommonMeadow.neg_ofVal, ← Finset.sum_neg_distrib]
    refine congrArg CommonMeadow.ofVal (Finset.sum_congr rfl fun x _ ↦ ?_)
    ring
  · have hbot_inv : meadowCrossEntropyInv p q = CommonMeadow.bot :=
      (meadowCrossEntropyInv_eq_bot_iff p q).2 hsub
    obtain ⟨x₀, hx₀p, hx₀q⟩ := Set.not_subset.1 hsub
    have hpx₀ : p x₀ ≠ 0 := (p.mem_support_iff x₀).1 hx₀p
    have hqx₀ : q x₀ = 0 := by
      by_contra hne
      exact hx₀q ((q.mem_support_iff x₀).2 hne)
    have hsum_bot :
        (∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow q x)) =
          CommonMeadow.bot :=
      (sum_commonMeadow_eq_bot_iff Finset.univ _).2
        ⟨x₀, Finset.mem_univ x₀, (crossEntropyNeg_term_eq_bot_iff p q x₀).2 ⟨hpx₀, hqx₀⟩⟩
    rw [hbot_inv, meadowCrossEntropyNeg_def, hsum_bot, CommonMeadow.neg_bot]

/-- Whenever some outcome $x$ has $p(x) = \tfrac{1}{2}$ and $q(x) = 0$, the common meadow
cross-entropy $H(p, q)$ evaluates to $\bot$. -/
theorem crossEntropy_eq_bot_of_half_zero [Fintype V] {p q : PMF V} {x : V}
    (hp : p x = 2⁻¹) (hq : q x = 0) :
    meadowCrossEntropyInv p q = CommonMeadow.bot := by
  refine (meadowCrossEntropyInv_eq_bot_iff p q).2 fun hsub ↦ ?_
  have hpx : p x ≠ 0 := by simp [hp]
  have hqx_mem := hsub ((p.mem_support_iff x).2 hpx)
  exact (q.mem_support_iff x).1 hqx_mem hq

/-- Concrete witness on `Bool` where $p(\mathrm{false}) = \tfrac{1}{2}$,
$q(\mathrm{false}) = 0$, and $H(p, q) = \bot$. -/
theorem exists_bool_crossEntropy_eq_bot :
    ∃ (p q : PMF Bool), p false = 2⁻¹ ∧ q false = 0 ∧
      meadowCrossEntropyInv p q = CommonMeadow.bot := by
  refine ⟨PMF.uniformFintype Bool, PMF.pure true, ?_, ?_, ?_⟩
  · simp
  · simp [PMF.pure_apply]
  · exact crossEntropy_eq_bot_of_half_zero (x := false) (by simp) (by simp [PMF.pure_apply])

/-- Sequential expected value $\overline{E}_p^V(F) = \sum_{x \in V} p(x) \leftmult F(x)$ of
$F : V \to \mathbb{R}_\bot$ with respect to $p : \mathrm{PMF}\,V$ on a finite type $V$. -/
noncomputable def seqExpectedValue [Fintype V] (p : PMF V) (F : V → CommonMeadow ℝ) :
    CommonMeadow ℝ :=
  ∑ x : V, pmfProbMeadow p x ⋉ F x

/-- Definitional unfolding of `seqExpectedValue`. -/
lemma seqExpectedValue_def [Fintype V] (p : PMF V) (F : V → CommonMeadow ℝ) :
    seqExpectedValue p F = ∑ x : V, pmfProbMeadow p x ⋉ F x := rfl

/-- Sequential expected value equals $\bot$ if and only if some outcome $x$ with $p(x) \neq 0$
has $F(x) = \bot$. -/
theorem seqExpectedValue_eq_bot_iff [Fintype V] (p : PMF V) (F : V → CommonMeadow ℝ) :
    seqExpectedValue p F = CommonMeadow.bot ↔ ∃ x : V, p x ≠ 0 ∧ F x = CommonMeadow.bot := by
  rw [seqExpectedValue_def, sum_commonMeadow_eq_bot_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, _, hx⟩
    by_cases hpx : p x = 0
    · have hp0 : pmfProbMeadow p x = 0 := (pmfProbMeadow_eq_zero_iff p x).2 hpx
      simp [hp0] at hx
    · have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
      rw [pmfProbMeadow_def, CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne'] at hx
      rcases hFx : F x with _ | y
      · exact ⟨x, hpx, hFx⟩
      · simp [hFx, CommonMeadow.some_eq_ofVal] at hx
  · rintro ⟨x, hpx, hFx⟩
    have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
    refine ⟨x, Finset.mem_univ x, ?_⟩
    rw [pmfProbMeadow_def, hFx, CommonMeadow.leftSeqMul_bot_right_of_ne_zero hp_pos.ne']

/-- Sequential expected value takes an ordinary real value (different from $\bot$) if and only if
$F(x) \neq \bot$ for every $x$ with $p(x) \neq 0$. -/
theorem seqExpectedValue_ne_bot_iff [Fintype V] (p : PMF V) (F : V → CommonMeadow ℝ) :
    seqExpectedValue p F ≠ CommonMeadow.bot ↔ ∀ x : V, p x ≠ 0 → F x ≠ CommonMeadow.bot := by
  rw [ne_eq, seqExpectedValue_eq_bot_iff]
  push Not
  rfl

/-- Meadow Shannon entropy is the sequential expected value of $x \mapsto \log_2(1 / p(x))$. -/
theorem meadowEntropyInv_eq_seqExpectedValue [Fintype V] (p : PMF V) :
    meadowEntropyInv p =
      seqExpectedValue p fun x ↦ CommonMeadow.meadowLog2 (1 / pmfProbMeadow p x) := rfl

/-- Meadow cross-entropy is the sequential expected value of $x \mapsto \log_2(1 / q(x))$. -/
theorem meadowCrossEntropyInv_eq_seqExpectedValue [Fintype V] (p q : PMF V) :
    meadowCrossEntropyInv p q =
      seqExpectedValue p fun x ↦ CommonMeadow.meadowLog2 (1 / pmfProbMeadow q x) := rfl

end MeadowEntropyAndCrossEntropy

section MeadowDivergences

variable {V : Type*}

/-- Kullback–Leibler divergence $D_{\mathrm{KL}}(p \Vert q) =
\sum_{x \in V} p(x) \leftmult \log_2(p(x) / q(x))$ in $\mathbb{R}_{\bot,\log_2,\leftmult}$. -/
noncomputable def meadowKLDiv [Fintype V] (p q : PMF V) : CommonMeadow ℝ :=
  ∑ x : V, pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow p x / pmfProbMeadow q x)

/-- Definitional unfolding of `meadowKLDiv`. -/
lemma meadowKLDiv_def [Fintype V] (p q : PMF V) :
    meadowKLDiv p q =
      ∑ x : V,
        pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow p x / pmfProbMeadow q x) :=
  rfl

/-- Meadow KL divergence is the sequential expected value of
$x \mapsto \log_2(p(x) / q(x))$. -/
theorem meadowKLDiv_eq_seqExpectedValue [Fintype V] (p q : PMF V) :
    meadowKLDiv p q =
      seqExpectedValue p fun x ↦
        CommonMeadow.meadowLog2 (pmfProbMeadow p x / pmfProbMeadow q x) := rfl

private lemma klDiv_term_eq_bot_iff (p q : PMF V) (x : V) :
    pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow p x / pmfProbMeadow q x) =
        CommonMeadow.bot ↔
      p x ≠ 0 ∧ q x = 0 := by
  by_cases hpx : p x = 0
  · have hp0 : pmfProbMeadow p x = 0 := (pmfProbMeadow_eq_zero_iff p x).2 hpx
    simp [hp0, hpx]
  · have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
    by_cases hqx : q x = 0
    · simp [pmfProbMeadow_def, hp_pos.ne', hpx, hqx]
    · have hq_pos : 0 < (q x).toReal := pmf_toReal_pos_of_ne_zero hqx
      have hdiv_pos : 0 < (p x).toReal / (q x).toReal := div_pos hp_pos hq_pos
      rw [pmfProbMeadow_def, pmfProbMeadow_def,
        CommonMeadow.div_ofVal_of_ne_zero _ hq_pos.ne',
        CommonMeadow.meadowLog2_ofVal_of_pos hdiv_pos,
        CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne', CommonMeadow.mul_ofVal]
      simp [hqx]

private lemma klDiv_term_eq_ofVal {p q : PMF V} (hsub : p.support ⊆ q.support) (x : V) :
    pmfProbMeadow p x ⋉ CommonMeadow.meadowLog2 (pmfProbMeadow p x / pmfProbMeadow q x) =
      CommonMeadow.ofVal ((p x).toReal * Real.logb 2 ((p x).toReal / (q x).toReal)) := by
  by_cases hpx : p x = 0
  · have hp0 : pmfProbMeadow p x = 0 := (pmfProbMeadow_eq_zero_iff p x).2 hpx
    simp [hp0, hpx]
  · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
    have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
    have hq_pos : 0 < (q x).toReal := pmf_toReal_pos_of_ne_zero hqx
    have hdiv_pos : 0 < (p x).toReal / (q x).toReal := div_pos hp_pos hq_pos
    rw [pmfProbMeadow_def, pmfProbMeadow_def,
      CommonMeadow.div_ofVal_of_ne_zero _ hq_pos.ne',
      CommonMeadow.meadowLog2_ofVal_of_pos hdiv_pos,
      CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne', CommonMeadow.mul_ofVal]

/-- Meadow KL divergence equals $\bot$ if and only if
$\mathrm{supp}(p) \not\subseteq \mathrm{supp}(q)$. -/
theorem meadowKLDiv_eq_bot_iff [Fintype V] (p q : PMF V) :
    meadowKLDiv p q = CommonMeadow.bot ↔ ¬ (p.support ⊆ q.support) := by
  rw [meadowKLDiv_def, sum_commonMeadow_eq_bot_iff, Set.not_subset]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, _, hx⟩
    obtain ⟨hpx, hqx⟩ := (klDiv_term_eq_bot_iff p q x).1 hx
    exact ⟨x, (p.mem_support_iff x).2 hpx, by simp [PMF.mem_support_iff, hqx]⟩
  · rintro ⟨x, hxp, hxq⟩
    refine ⟨x, Finset.mem_univ x, (klDiv_term_eq_bot_iff p q x).2 ⟨?_, ?_⟩⟩
    · exact (p.mem_support_iff x).1 hxp
    · by_contra hne
      exact hxq ((q.mem_support_iff x).2 hne)

/-- When $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, meadow KL divergence evaluates to the
embedded base-2 KL divergence. -/
theorem meadowKLDiv_eq_ofVal_of_subset [Fintype V] {p q : PMF V}
    (hsub : p.support ⊆ q.support) :
    meadowKLDiv p q = CommonMeadow.ofVal (klDivLog2 p q) := by
  rw [meadowKLDiv_def, klDivLog2_def, ← sum_ofVal]
  exact Finset.sum_congr rfl fun x _ ↦ klDiv_term_eq_ofVal hsub x

/-- Jensen–Shannon divergence $D_{\mathrm{JS}}(p \Vert q) = D_{\mathrm{KL}}(p \Vert m) +
D_{\mathrm{KL}}(q \Vert m)$ with midpoint mixture $m = \tfrac{1}{2} p + \tfrac{1}{2} q$ in
$\mathbb{R}_{\bot,\log_2,\leftmult}$. -/
noncomputable def meadowJSDiv [Fintype V] (p q : PMF V) : CommonMeadow ℝ :=
  let m := p.mix (show (2⁻¹ : NNReal) + 2⁻¹ = 1 by ext; norm_num) q
  meadowKLDiv p m + meadowKLDiv q m

/-- Definitional unfolding of `meadowJSDiv`. -/
lemma meadowJSDiv_def [Fintype V] (p q : PMF V) :
    meadowJSDiv p q =
      let m := p.mix (show (2⁻¹ : NNReal) + 2⁻¹ = 1 by ext; norm_num) q
      meadowKLDiv p m + meadowKLDiv q m := rfl

private lemma support_subset_mix_left {p q : PMF V} :
    p.support ⊆ (p.mix (show (2⁻¹ : NNReal) + 2⁻¹ = 1 by ext; norm_num) q).support := by
  have hpos : (0 : NNReal) < 2⁻¹ := by norm_num
  rw [PMF.support_mix hpos hpos]
  exact Set.subset_union_left

private lemma support_subset_mix_right {p q : PMF V} :
    q.support ⊆ (p.mix (show (2⁻¹ : NNReal) + 2⁻¹ = 1 by ext; norm_num) q).support := by
  have hpos : (0 : NNReal) < 2⁻¹ := by norm_num
  rw [PMF.support_mix hpos hpos]
  exact Set.subset_union_right

/-- Jensen–Shannon divergence in $\mathbb{R}_{\bot,\log_2,\leftmult}$ never evaluates to $\bot$
for any pair of probability mass functions $p, q$. -/
theorem meadowJSDiv_ne_bot [Fintype V] (p q : PMF V) :
    meadowJSDiv p q ≠ CommonMeadow.bot := by
  rw [meadowJSDiv_def]
  dsimp only
  rw [meadowKLDiv_eq_ofVal_of_subset support_subset_mix_left,
    meadowKLDiv_eq_ofVal_of_subset support_subset_mix_right, CommonMeadow.add_ofVal]
  exact CommonMeadow.ofVal_ne_bot _

/-- Common meadow Jensen–Shannon divergence equals the embedded scaled real Jensen–Shannon
divergence $2 D_{\mathrm{JS}}(P_p \Vert P_q) / \log 2$. -/
theorem meadowJSDiv_eq_ofVal_jensenShannonDiv [Fintype V] (p q : PMF V) :
    meadowJSDiv p q =
      CommonMeadow.ofVal
        ((@jensenShannonDiv V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q)).toReal * 2 /
          Real.log 2) := by
  have hhalf : (2⁻¹ : NNReal) + 2⁻¹ = 1 := by ext; norm_num
  set m := p.mix hhalf q
  rw [meadowJSDiv_def]
  dsimp only
  rw [meadowKLDiv_eq_ofVal_of_subset support_subset_mix_left,
    meadowKLDiv_eq_ofVal_of_subset support_subset_mix_right, CommonMeadow.add_ofVal,
    klDivLog2_eq_toReal_klDiv_top_div_log_two support_subset_mix_left,
    klDivLog2_eq_toReal_klDiv_top_div_log_two support_subset_mix_right]
  congr 1
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hsub1 : p.support ⊆ m.support := support_subset_mix_left
  have hsub2 : q.support ⊆ m.support := support_subset_mix_right
  have hkp : klDiv p.toMeasure m.toMeasure ≠ ∞ := by
    have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p m
    rw [pmfCrossEntropy_fintype hsub1] at hce
    intro htop
    rw [htop, add_top] at hce
    exact ENNReal.ofReal_ne_top hce
  have hkq : klDiv q.toMeasure m.toMeasure ≠ ∞ := by
    have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv q m
    rw [pmfCrossEntropy_fintype hsub2] at hce
    intro htop
    rw [htop, add_top] at hce
    exact ENNReal.ofReal_ne_top hce
  have hjs : (jensenShannonDiv p.toMeasure q.toMeasure).toReal =
      (2⁻¹ : ℝ) * (klDiv p.toMeasure m.toMeasure).toReal +
        (2⁻¹ : ℝ) * (klDiv q.toMeasure m.toMeasure).toReal := by
    rw [jensenShannonDiv_def, ← PMF.toMeasure_mix hhalf p q,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hkp)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hkq),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  rw [hjs]
  ring

end MeadowDivergences

section SuppesOnoArithmetic

variable {V : Type*}

/-- Suppes–Ono totalized division on $\mathbb{R}$, setting $x / 0 = 0$. -/
noncomputable def suppesOnoDiv (x y : ℝ) : ℝ := by
  classical exact if y = 0 then 0 else x / y

/-- Definitional unfolding of `suppesOnoDiv`. -/
lemma suppesOnoDiv_def (x y : ℝ) :
    suppesOnoDiv x y = by classical exact if y = 0 then 0 else x / y := rfl

/-- Suppes–Ono totalized binary logarithm on $\mathbb{R}$, setting $\log_2(x) = 0$ for
$x \le 0$. -/
noncomputable def suppesOnoLog2 (x : ℝ) : ℝ := by
  classical exact if 0 < x then Real.logb 2 x else 0

/-- Definitional unfolding of `suppesOnoLog2`. -/
lemma suppesOnoLog2_def (x : ℝ) :
    suppesOnoLog2 x = by classical exact if 0 < x then Real.logb 2 x else 0 := rfl

@[simp]
lemma suppesOnoLog2_of_nonpos {x : ℝ} (hx : x ≤ 0) : suppesOnoLog2 x = 0 := by
  classical
  change (if 0 < x then Real.logb 2 x else 0) = 0
  simp [not_lt.mpr hx]

lemma suppesOnoLog2_zero : suppesOnoLog2 0 = 0 :=
  suppesOnoLog2_of_nonpos le_rfl

@[simp]
lemma suppesOnoLog2_of_pos {x : ℝ} (hx : 0 < x) : suppesOnoLog2 x = Real.logb 2 x := by
  classical
  change (if 0 < x then Real.logb 2 x else 0) = Real.logb 2 x
  simp [hx]

/-- Under Suppes–Ono totalized binary logarithm, the negated expected logarithm reproduces
base-2 Shannon entropy for every probability mass function. -/
theorem suppesOnoEntropy_eq_shannonEntropyLog2 [Fintype V] (p : PMF V) :
    -(∑ x : V, (p x).toReal * suppesOnoLog2 (p x).toReal) = shannonEntropyLog2 p := by
  rw [shannonEntropyLog2_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hp_pos : 0 < (p x).toReal := pmf_toReal_pos_of_ne_zero hpx
    rw [suppesOnoLog2_of_pos hp_pos]
    ring

/-- On `Bool`, Suppes–Ono cross-entropy assigns a finite real value `0` even when
$p(\mathrm{false}) = \tfrac{1}{2}$ and $q(\mathrm{false}) = 0$, whereas common meadow
cross-entropy distinguishes the zero-denominator singularity by returning $\bot$. -/
theorem suppesOnoCrossEntropy_fails_distinguish_zero :
    ∃ (p q : PMF Bool), p false = 2⁻¹ ∧ q false = 0 ∧
      -(∑ x : Bool, (p x).toReal * suppesOnoLog2 (q x).toReal) = 0 ∧
      meadowCrossEntropyInv p q = CommonMeadow.bot := by
  refine ⟨PMF.uniformFintype Bool, PMF.pure true, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [PMF.pure_apply]
  · simp [PMF.pure_apply]
  · exact crossEntropy_eq_bot_of_half_zero (x := false) (by simp) (by simp [PMF.pure_apply])

/-- On a three-element sample space `Fin 3`, Suppes–Ono cross-entropy assigns the finite real
value $\tfrac{1}{2}$ when $p = (\tfrac{1}{2}, \tfrac{1}{2}, 0)$ and
$q = (0, \tfrac{1}{2}, \tfrac{1}{2})$ despite $p(0) = \tfrac{1}{2}$ and $q(0) = 0$, whereas
common meadow cross-entropy returns $\bot$. -/
theorem suppesOnoCrossEntropy_finThree_half :
    ∃ (p q : PMF (Fin 3)), p 0 = 2⁻¹ ∧ q 0 = 0 ∧
      -(∑ x : Fin 3, (p x).toReal * suppesOnoLog2 (q x).toReal) = 1 / 2 ∧
      meadowCrossEntropyInv p q = CommonMeadow.bot := by
  let p : PMF (Fin 3) := PMF.ofFintype ![2⁻¹, 2⁻¹, 0] (by
    rw [Fin.sum_univ_three]
    simp [ENNReal.inv_two_add_inv_two])
  let q : PMF (Fin 3) := PMF.ofFintype ![0, 2⁻¹, 2⁻¹] (by
    rw [Fin.sum_univ_three]
    simp [ENNReal.inv_two_add_inv_two])
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · simp [p]
  · simp [q]
  · rw [Fin.sum_univ_three]
    have hlog_half : Real.logb 2 ((2 : ℝ)⁻¹) = -1 := by
      rw [Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    simp [p, q, hlog_half]
  · exact crossEntropy_eq_bot_of_half_zero (x := 0) (by simp [p]) (by simp [q])

end SuppesOnoArithmetic

end Papers.arxiv_2502_07148
