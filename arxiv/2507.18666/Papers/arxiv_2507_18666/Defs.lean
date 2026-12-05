module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Fidalgo, Puyuan Ye, "Simulating
   Evolvability as a Learning Algorithm: Empirical Investigations on Distribution Sensitivity,
   Robustness, and Constraint Tradeoffs", arXiv:2507.18666, https://arxiv.org/abs/2507.18666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.MachineLearning.StatisticalQuery.Basic
public import CslibFrontier.MachineLearning.StatisticalQuery.Simulation
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evolvability Framework and Boolean Function Classes (`arXiv:2507.18666`, Sections 3–4)

This module formalizes the mathematical foundations of Valiant's evolvability model and the six
Boolean function classes, mutator variants, and input distributions studied in Sections 3 and 4 of
Fidalgo and Ye (`arXiv:2507.18666`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2507_18666.boolSign`: maps `Bool` to `{-1, 1} ⊂ ℝ` via `true ↦ 1`, `false ↦ -1`.
* `Papers.arxiv_2507_18666.perf`: true performance `Perf_f(r, D_n)` (`main.tex:78`).
* `Papers.arxiv_2507_18666.empiricalPerf`: sample performance `Perf_f(r, D_n, s)` (`main.tex:84`).
* `Papers.arxiv_2507_18666.beneficialSet`, `Papers.arxiv_2507_18666.neutralSet`: beneficial and
  neutral mutation neighborhoods `Bene` and `Neut` (`main.tex:90`, `main.tex:96`).
* `Papers.arxiv_2507_18666.mutatorStepPMF`, `Papers.arxiv_2507_18666.strictMutatorStepPMF`:
  Valiant's neutral-permitting mutator and the strictly beneficial (`no-neutral`) mutator
  (`main.tex:99`, `main.tex:133-157`, `main.tex:169-170`).
* `Papers.arxiv_2507_18666.EvolutionarySystem`, `Papers.arxiv_2507_18666.IsEvolvableAt`,
  `Papers.arxiv_2507_18666.IsFixedInitEvolvableAt`,
  `Papers.arxiv_2507_18666.IsStrictlyBeneficialEvolvableAt`: arbitrary-initialization,
  fixed-initialization, and strictly beneficial evolvability predicates (`main.tex:101-107`,
  `main.tex:167-173`).
* `Papers.arxiv_2507_18666.monotoneConjunction`, `Papers.arxiv_2507_18666.monotoneDisjunction`,
  `Papers.arxiv_2507_18666.generalConjunction`, `Papers.arxiv_2507_18666.generalDisjunction`,
  `Papers.arxiv_2507_18666.parityOn`, `Papers.arxiv_2507_18666.majority`,
  `Papers.arxiv_2507_18666.majorityOn`: the six Boolean function classes and `k`-subset majority
  hypotheses (`main.tex:121-123`, `main.tex:176-178`).
* `Papers.arxiv_2507_18666.uniformDist`, `Papers.arxiv_2507_18666.productBernoulliDist`,
  `Papers.arxiv_2507_18666.biasedBernoulli075Dist`: input distributions on `{0, 1}^n`
  (`main.tex:159-163`).

## Main results

* `Papers.arxiv_2507_18666.perf_eq_corr`: `perf D f r` equals upstream statistical-query
  correlation `Cslib.MachineLearning.StatisticalQuery.corr D f r`.
* `Papers.arxiv_2507_18666.perf_mem_Icc`, `Papers.arxiv_2507_18666.perf_eq_one_iff`:
  `perf D f r ∈ [-1, 1]`, with `perf D f r = 1` iff `r` and `f` agree on `D.support`
  (`main.tex:81`).
* `Papers.arxiv_2507_18666.empiricalPerf_concentration`: Hoeffding concentration of empirical
  performance around true performance (`main.tex:81-85`).
* `Papers.arxiv_2507_18666.majority_eq_true_iff_half_le_weight`: `majority n x = true` iff at
  least `n / 2` coordinates equal `true` (`main.tex:121`).
* `Papers.arxiv_2507_18666.productBernoulliDist_half_eq_uniformDist`: fair product Bernoulli
  sampling coincides with the uniform distribution on `BitString n`.
-/

public section

namespace Papers.arxiv_2507_18666

open Finset
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Boolean `±1` encoding and performance metric (`main.tex:75-85`) -/

/-- Encodes `Bool` into `{-1, 1} ⊂ ℝ` using the convention of `main.tex:121` where `true` maps to
`+1` and `false` maps to `-1`. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem boolSign_true : boolSign true = 1 := by rfl

@[simp]
theorem boolSign_false : boolSign false = -1 := by rfl

/-- `boolSign` is the negation of the Fourier character sign `Cslib.BitString.signVal`. -/
theorem boolSign_eq_neg_signVal (b : Bool) : boolSign b = -Cslib.BitString.signVal b := by
  cases b <;> norm_num [boolSign, Cslib.BitString.signVal]

@[simp]
theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

/-- Pairwise products of `boolSign` coincide with pairwise products of `Cslib.BitString.signVal`. -/
theorem boolSign_mul_boolSign_eq_signVal_mul (a b : Bool) :
    boolSign a * boolSign b = Cslib.BitString.signVal a * Cslib.BitString.signVal b := by
  rw [boolSign_eq_neg_signVal, boolSign_eq_neg_signVal, neg_mul_neg]

/-- Product of `boolSign` values equals `1` on agreement and `-1` on disagreement. -/
theorem boolSign_mul_boolSign (a b : Bool) :
    boolSign a * boolSign b = if a = b then 1 else -1 := by
  rw [boolSign_mul_boolSign_eq_signVal_mul, Cslib.BitString.signVal_mul_signVal]

@[simp]
theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

@[simp]
theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- True performance `Perf_f(r, D_n) = ∑_x f(x) r(x) D_n(x)` of a candidate representation `r` with
respect to target `f` under distribution `D` on `n`-bit inputs (`main.tex:78`). -/
noncomputable def perf {n : ℕ} (D : PMF (Cslib.BitString n))
    (f r : Cslib.BooleanFunction n) : ℝ :=
  ∑ x, (D x).toReal * (boolSign (f x) * boolSign (r x))

/-- `perf D f r` coincides with `Cslib.MachineLearning.StatisticalQuery.corr D f r`. -/
theorem perf_eq_corr {n : ℕ} (D : PMF (Cslib.BitString n)) (f r : Cslib.BooleanFunction n) :
    perf D f r = Cslib.MachineLearning.StatisticalQuery.corr D f r := by
  simp only [perf, Cslib.MachineLearning.StatisticalQuery.corr,
    boolSign_mul_boolSign_eq_signVal_mul]

/-- Performance equals `1 - 2 * disagreement D f r`. -/
theorem perf_eq_one_sub_two_mul_disagreement {n : ℕ} (D : PMF (Cslib.BitString n))
    (f r : Cslib.BooleanFunction n) :
    perf D f r = 1 - 2 * Cslib.MachineLearning.StatisticalQuery.disagreement D f r := by
  rw [perf_eq_corr, Cslib.MachineLearning.StatisticalQuery.corr_eq_one_sub_two_mul_disagreement]

/-- Performance is symmetric in target and hypothesis. -/
theorem perf_comm {n : ℕ} (D : PMF (Cslib.BitString n)) (f r : Cslib.BooleanFunction n) :
    perf D f r = perf D r f := by
  rw [perf_eq_corr, perf_eq_corr, Cslib.MachineLearning.StatisticalQuery.corr_comm]

@[simp]
theorem perf_self {n : ℕ} (D : PMF (Cslib.BitString n)) (f : Cslib.BooleanFunction n) :
    perf D f f = 1 := by
  rw [perf_eq_corr, Cslib.MachineLearning.StatisticalQuery.corr_self]

/-- Pointwise output negation of the hypothesis negates performance. -/
theorem perf_not_right {n : ℕ} (D : PMF (Cslib.BitString n)) (f r : Cslib.BooleanFunction n) :
    perf D f (fun x ↦ !r x) = -perf D f r := by
  rw [perf_eq_corr, perf_eq_corr, Cslib.MachineLearning.StatisticalQuery.corr_not_right]

/-- Pointwise output negation of both target and hypothesis preserves performance. -/
theorem perf_not_both {n : ℕ} (D : PMF (Cslib.BitString n)) (f r : Cslib.BooleanFunction n) :
    perf D (fun x ↦ !f x) (fun x ↦ !r x) = perf D f r := by
  rw [perf_not_right, perf_comm, perf_not_right, perf_comm, neg_neg]

/-- Reindexing inputs along a measure-preserving equivalence `e` preserves performance. -/
theorem perf_comp_equiv {n : ℕ} (D : PMF (Cslib.BitString n))
    (e : Cslib.BitString n ≃ Cslib.BitString n) (he : ∀ x, D (e x) = D x)
    (f r : Cslib.BooleanFunction n) :
    perf D (f ∘ e) (r ∘ e) = perf D f r := by
  unfold perf
  calc ∑ x, (D x).toReal * (boolSign ((f ∘ e) x) * boolSign ((r ∘ e) x))
      = ∑ x, (D (e x)).toReal * (boolSign (f (e x)) * boolSign (r (e x))) := by
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [Function.comp_apply, he x]
    _ = ∑ y, (D y).toReal * (boolSign (f y) * boolSign (r y)) :=
        Equiv.sum_comp e (fun y ↦ (D y).toReal * (boolSign (f y) * boolSign (r y)))

private theorem disagreement_nonneg {n : ℕ} (D : PMF (Cslib.BitString n))
    (f r : Cslib.BooleanFunction n) :
    0 ≤ Cslib.MachineLearning.StatisticalQuery.disagreement D f r := by
  refine sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  split_ifs <;> norm_num

private theorem disagreement_le_one {n : ℕ} (D : PMF (Cslib.BitString n))
    (f r : Cslib.BooleanFunction n) :
    Cslib.MachineLearning.StatisticalQuery.disagreement D f r ≤ 1 := by
  calc Cslib.MachineLearning.StatisticalQuery.disagreement D f r
      ≤ ∑ x, (D x).toReal * 1 := by
        refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs <;> norm_num
    _ = 1 := by simp only [mul_one, Cslib.Probability.PMF.sum_toReal]

/-- True performance lies in `[-1, 1]` (`main.tex:81`). -/
theorem perf_mem_Icc {n : ℕ} (D : PMF (Cslib.BitString n)) (f r : Cslib.BooleanFunction n) :
    perf D f r ∈ Set.Icc (-1) 1 := by
  rw [perf_eq_one_sub_two_mul_disagreement]
  have h0 := disagreement_nonneg D f r
  have h1 := disagreement_le_one D f r
  exact ⟨by linarith, by linarith⟩

/-- Performance equals `1` if and only if `r` agrees with `f` on every input of nonzero probability
under `D` (`main.tex:81`). -/
theorem perf_eq_one_iff {n : ℕ} (D : PMF (Cslib.BitString n)) (f r : Cslib.BooleanFunction n) :
    perf D f r = 1 ↔ ∀ x ∈ D.support, r x = f x := by
  rw [perf_eq_one_sub_two_mul_disagreement]
  rw [show (1 - 2 * Cslib.MachineLearning.StatisticalQuery.disagreement D f r = 1) ↔
      Cslib.MachineLearning.StatisticalQuery.disagreement D f r = 0 by
    constructor <;> intro h <;> linarith]
  unfold Cslib.MachineLearning.StatisticalQuery.disagreement
  rw [sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (by split_ifs <;> norm_num))]
  constructor
  · intro h x hx
    have hx0 := h x (mem_univ x)
    have hDpos : 0 < (D x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff D x).mp hx) (D.apply_ne_top x)
    by_contra hne
    have hne' : f x ≠ r x := fun heq ↦ hne heq.symm
    simp only [hne', ↓reduceIte, mul_one] at hx0
    linarith
  · intro h x _
    by_cases hx : x ∈ D.support
    · simp only [h x hx, ↓reduceIte, mul_zero]
    · have hDx : D x = 0 := not_not.mp ((PMF.mem_support_iff D x).not.mp hx)
      simp only [hDx, ENNReal.toReal_zero, zero_mul]

/-- Empirical performance `Perf_f(r, D_n, s) = (1 / s) ∑_{i=1}^s f(x_i) r(x_i)` over an `s`-element
sample (`main.tex:84`). -/
noncomputable def empiricalPerf {n s : ℕ} (f r : Cslib.BooleanFunction n)
    (sample : Fin s → Cslib.BitString n) : ℝ :=
  (∑ i, boolSign (f (sample i)) * boolSign (r (sample i))) / s

/-- On any nonempty sample (`0 < s`), empirical performance lies in `[-1, 1]`. -/
theorem empiricalPerf_mem_Icc {n s : ℕ} (hs : 0 < s) (f r : Cslib.BooleanFunction n)
    (sample : Fin s → Cslib.BitString n) :
    empiricalPerf f r sample ∈ Set.Icc (-1) 1 := by
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hlow : -(s : ℝ) ≤ ∑ i, boolSign (f (sample i)) * boolSign (r (sample i)) := by
    calc -(s : ℝ) = ∑ _i : Fin s, (-1 : ℝ) := by simp [Finset.sum_const]
      _ ≤ ∑ i, boolSign (f (sample i)) * boolSign (r (sample i)) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [boolSign_mul_boolSign]
          split_ifs <;> norm_num
  have hhigh : ∑ i, boolSign (f (sample i)) * boolSign (r (sample i)) ≤ s := by
    calc ∑ i, boolSign (f (sample i)) * boolSign (r (sample i))
        ≤ ∑ _i : Fin s, (1 : ℝ) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [boolSign_mul_boolSign]
          split_ifs <;> norm_num
      _ = s := by simp [Finset.sum_const]
  unfold empiricalPerf
  exact ⟨(le_div_iff₀ hsR).mpr (by linarith), (div_le_iff₀ hsR).mpr (by linarith)⟩

/-- Statistical query corresponding to evaluating performance of candidate `r`. -/
def perfQuery {n : ℕ} (r : Cslib.BooleanFunction n) :
    Cslib.MachineLearning.StatisticalQuery.Query (Cslib.BitString n) where
  toFun x y := boolSign y * boolSign (r x)
  abs_le_one' x y := by rw [abs_mul, abs_boolSign, abs_boolSign, mul_one]

/-- Evaluation formula for `perfQuery r`. -/
@[simp]
theorem perfQuery_apply {n : ℕ} (r : Cslib.BooleanFunction n) (x : Cslib.BitString n) (y : Bool) :
    perfQuery r x y = boolSign y * boolSign (r x) := by rfl

/-- The statistical-query expectation of `perfQuery r` equals `perf D f r`. -/
theorem expect_perfQuery_eq_perf {n : ℕ} (D : PMF (Cslib.BitString n))
    (f r : Cslib.BooleanFunction n) :
    Cslib.MachineLearning.StatisticalQuery.expect D f (perfQuery r) = perf D f r := by rfl

/-- The empirical statistical query of `perfQuery r` on labelled sample `(x_i, f(x_i))` equals
`empiricalPerf f r sample`. -/
theorem empirical_perfQuery_eq_empiricalPerf {n s : ℕ} (f r : Cslib.BooleanFunction n)
    (sample : Fin s → Cslib.BitString n) :
    Cslib.MachineLearning.StatisticalQuery.empirical (perfQuery r)
      (fun i ↦ (sample i, f (sample i))) = empiricalPerf f r sample := by rfl

/-- Hoeffding concentration of empirical performance around true performance (`main.tex:81-85`):
an `s`-sample empirical estimate deviates from `perf D f r` by at least `γ ≥ 0` with probability at
most `2 * exp (-(s * γ^2) / 2)`. -/
theorem empiricalPerf_concentration {n s : ℕ} (D : PMF (Cslib.BitString n))
    (f r : Cslib.BooleanFunction n) {γ : ℝ} (hγ : 0 ≤ γ) :
    (Cslib.Probability.PMF.pi fun _ : Fin s ↦ D).toOuterMeasure
      {sample | γ ≤ |empiricalPerf f r sample - perf D f r|} ≤
        ENNReal.ofReal (2 * Real.exp (-(s * γ ^ 2) / 2)) := by
  refine Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le D
    (fun x ↦ boolSign (f x) * boolSign (r x))
    (fun x ↦ by rw [abs_mul, abs_boolSign, abs_boolSign, mul_one]) hγ

/-! ### Beneficial/neutral mutations, mutators, and evolvability (`main.tex:87-107, 165-174`) -/

/-- Beneficial mutation set `Bene = {r' ∈ N | v(r') ≥ v(r) + t}` (`main.tex:90`). -/
noncomputable def beneficialSet {R : Type*} (N : Finset R) (v : R → ℝ)
    (t : ℝ) (r : R) : Finset R :=
  by classical exact N.filter fun r' ↦ v r + t ≤ v r'

/-- Neutral mutation set `Neut = {r' ∈ N | v(r') ≥ v(r) - t} \ Bene` (`main.tex:96`). -/
noncomputable def neutralSet {R : Type*} [DecidableEq R] (N : Finset R) (v : R → ℝ)
    (t : ℝ) (r : R) : Finset R :=
  (by classical exact N.filter fun r' ↦ v r - t ≤ v r') \ beneficialSet N v t r

/-- Membership characterization for `beneficialSet`. -/
theorem mem_beneficialSet_iff {R : Type*} {N : Finset R} {v : R → ℝ}
    {t : ℝ} {r r' : R} :
    r' ∈ beneficialSet N v t r ↔ r' ∈ N ∧ v r + t ≤ v r' := by
  classical
  simp only [beneficialSet, mem_filter]

/-- Membership characterization for `neutralSet`. -/
theorem mem_neutralSet_iff {R : Type*} [DecidableEq R] {N : Finset R} {v : R → ℝ}
    {t : ℝ} {r r' : R} :
    r' ∈ neutralSet N v t r ↔ r' ∈ N ∧ v r - t ≤ v r' ∧ v r' < v r + t := by
  simp only [neutralSet, mem_sdiff, mem_beneficialSet_iff, not_and, not_le]
  have hlow_iff : r' ∈ (by classical exact N.filter fun q ↦ v r - t ≤ v q) ↔
      r' ∈ N ∧ v r - t ≤ v r' := by
    classical
    simp only [mem_filter]
  rw [hlow_iff]
  constructor
  · rintro ⟨⟨hN, hlow⟩, hhigh⟩
    exact ⟨hN, hlow, hhigh hN⟩
  · rintro ⟨hN, hlow, hhigh⟩
    exact ⟨⟨hN, hlow⟩, fun _ ↦ hhigh⟩

/-- `beneficialSet` and `neutralSet` are disjoint subsets of the neighborhood `N`. -/
theorem disjoint_beneficialSet_neutralSet {R : Type*} [DecidableEq R] (N : Finset R)
    (v : R → ℝ) (t : ℝ) (r : R) :
    Disjoint (beneficialSet N v t r) (neutralSet N v t r) :=
  disjoint_sdiff_self_right

/-- Standard Valiant mutator step (`main.tex:99`, Algorithm 1 lines 143–149): selects uniformly
from `beneficialSet` if nonempty, otherwise uniformly from `neutralSet` if nonempty, and otherwise
returns `none` (terminating evolution). -/
noncomputable def mutatorStepPMF {R : Type*} [DecidableEq R] (N : Finset R) (v : R → ℝ)
    (t : ℝ) (r : R) : PMF (Option R) :=
  if hB : (beneficialSet N v t r).Nonempty then
    (Cslib.Probability.PMF.uniformOfFinset (beneficialSet N v t r) hB).map Option.some
  else if hN : (neutralSet N v t r).Nonempty then
    (Cslib.Probability.PMF.uniformOfFinset (neutralSet N v t r) hN).map Option.some
  else
    PMF.pure none

/-- Strictly beneficial (`no-neutral`) mutator step (`main.tex:169-170`, `main.tex:317`): selects
uniformly from `beneficialSet` if nonempty and terminates (`none`) when `beneficialSet` is empty. -/
noncomputable def strictMutatorStepPMF {R : Type*} (N : Finset R) (v : R → ℝ)
    (t : ℝ) (r : R) : PMF (Option R) :=
  if hB : (beneficialSet N v t r).Nonempty then
    (Cslib.Probability.PMF.uniformOfFinset (beneficialSet N v t r) hB).map Option.some
  else
    PMF.pure none

/-- When `beneficialSet` is nonempty, `mutatorStepPMF` samples uniformly from `beneficialSet`. -/
theorem mutatorStepPMF_of_beneficial_nonempty {R : Type*} [DecidableEq R] {N : Finset R}
    {v : R → ℝ} {t : ℝ} {r : R} (hB : (beneficialSet N v t r).Nonempty) :
    mutatorStepPMF N v t r =
      (Cslib.Probability.PMF.uniformOfFinset (beneficialSet N v t r) hB).map Option.some := by
  simp only [mutatorStepPMF, hB, ↓reduceDIte]

/-- When `beneficialSet` is empty and `neutralSet` is nonempty, `mutatorStepPMF` samples uniformly
from `neutralSet`. -/
theorem mutatorStepPMF_of_beneficial_empty_of_neutral_nonempty {R : Type*} [DecidableEq R]
    {N : Finset R} {v : R → ℝ} {t : ℝ} {r : R}
    (hB : beneficialSet N v t r = ∅) (hN : (neutralSet N v t r).Nonempty) :
    mutatorStepPMF N v t r =
      (Cslib.Probability.PMF.uniformOfFinset (neutralSet N v t r) hN).map Option.some := by
  have hnotB : ¬(beneficialSet N v t r).Nonempty := by simp [hB]
  simp only [mutatorStepPMF, hnotB, hN, ↓reduceDIte]

/-- When both `beneficialSet` and `neutralSet` are empty, `mutatorStepPMF` terminates (`none`). -/
theorem mutatorStepPMF_of_empty {R : Type*} [DecidableEq R] {N : Finset R} {v : R → ℝ}
    {t : ℝ} {r : R} (hB : beneficialSet N v t r = ∅) (hN : neutralSet N v t r = ∅) :
    mutatorStepPMF N v t r = PMF.pure none := by
  have hnotB : ¬(beneficialSet N v t r).Nonempty := by simp [hB]
  have hnotN : ¬(neutralSet N v t r).Nonempty := by simp [hN]
  simp only [mutatorStepPMF, hnotB, hnotN, ↓reduceDIte]

/-- When `beneficialSet` is nonempty, `strictMutatorStepPMF` samples uniformly from
`beneficialSet`. -/
theorem strictMutatorStepPMF_of_nonempty {R : Type*} {N : Finset R}
    {v : R → ℝ} {t : ℝ} {r : R} (hB : (beneficialSet N v t r).Nonempty) :
    strictMutatorStepPMF N v t r =
      (Cslib.Probability.PMF.uniformOfFinset (beneficialSet N v t r) hB).map Option.some := by
  simp only [strictMutatorStepPMF, hB, ↓reduceDIte]

/-- When `beneficialSet` is empty, `strictMutatorStepPMF` terminates immediately (`none`). -/
theorem strictMutatorStepPMF_of_empty {R : Type*} {N : Finset R}
    {v : R → ℝ} {t : ℝ} {r : R} (hB : beneficialSet N v t r = ∅) :
    strictMutatorStepPMF N v t r = PMF.pure none := by
  have hnotB : ¬(beneficialSet N v t r).Nonempty := by simp [hB]
  simp only [strictMutatorStepPMF, hnotB, ↓reduceDIte]

/-- When `beneficialSet` is nonempty, Valiant's mutator and the strictly beneficial mutator take
identical transition distributions. -/
theorem mutatorStepPMF_eq_strictMutatorStepPMF_of_nonempty {R : Type*} [DecidableEq R]
    {N : Finset R} {v : R → ℝ} {t : ℝ} {r : R} (hB : (beneficialSet N v t r).Nonempty) :
    mutatorStepPMF N v t r = strictMutatorStepPMF N v t r := by
  rw [mutatorStepPMF_of_beneficial_nonempty hB, strictMutatorStepPMF_of_nonempty hB]

/-- Iterated `g`-generation evolutionary Markov process with early halting on `none`
(Algorithm 1, `main.tex:138-155`). -/
noncomputable def evolveMarkov {R : Type*} (step : R → PMF (Option R)) : ℕ → R → PMF R
  | 0, r => PMF.pure r
  | g + 1, r =>
      (step r).bind fun next ↦
        match next with
        | some r' => evolveMarkov step g r'
        | none => PMF.pure r

@[simp]
theorem evolveMarkov_zero {R : Type*} (step : R → PMF (Option R)) (r : R) :
    evolveMarkov step 0 r = PMF.pure r := by rfl

@[simp]
theorem evolveMarkov_succ {R : Type*} (step : R → PMF (Option R)) (g : ℕ) (r : R) :
    evolveMarkov step (g + 1) r =
      (step r).bind fun next ↦
        match next with
        | some r' => evolveMarkov step g r'
        | none => PMF.pure r := by rfl

/-- Representation class and bounded local neighborhood structure for `n`-bit Boolean evolution. -/
@[ext]
structure EvolutionarySystem (n : ℕ) (R : Type*) where
  /-- Semantic Boolean function computed by each representation `r : R`. -/
  eval : R → Cslib.BooleanFunction n
  /-- Local mutation neighborhood `N(r, ε)` at error parameter `ε`. -/
  neighborhood : R → ℝ → Finset R

/-- Evolvability from arbitrary initial hypotheses (`main.tex:101-107`): starting from every initial
hypothesis `r₀ : R` and target `f ∈ C`, `g` generations of Valiant's mutator yield a hypothesis of
true performance `> 1 - ε` with probability at least `1 - δ` under valuation family `v`. -/
def IsEvolvableAt {n : ℕ} {R : Type*} [DecidableEq R] (sys : EvolutionarySystem n R)
    (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool)
    (D : PMF (Cslib.BitString n)) (v : Cslib.BooleanFunction n → R → ℝ)
    (t ε δ : ℝ) (g : ℕ) : Prop :=
  ∀ f ∈ C, ∀ r₀ : R,
    ENNReal.ofReal (1 - δ) ≤
      (evolveMarkov
        (fun r ↦ mutatorStepPMF (sys.neighborhood r ε) (v f) t r) g r₀).toOuterMeasure
        {r | 1 - ε < perf D f (sys.eval r)}

/-- Characterization of `IsEvolvableAt`. -/
theorem isEvolvableAt_iff {n : ℕ} {R : Type*} [DecidableEq R] (sys : EvolutionarySystem n R)
    (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool)
    (D : PMF (Cslib.BitString n)) (v : Cslib.BooleanFunction n → R → ℝ)
    (t ε δ : ℝ) (g : ℕ) :
    IsEvolvableAt sys C D v t ε δ g ↔
      ∀ f ∈ C, ∀ r₀ : R,
        ENNReal.ofReal (1 - δ) ≤
          (evolveMarkov
            (fun r ↦ mutatorStepPMF (sys.neighborhood r ε) (v f) t r) g r₀).toOuterMeasure
            {r | 1 - ε < perf D f (sys.eval r)} := by rfl

/-- Fixed-initialization evolvability (`main.tex:167, 171`): requires high-probability convergence
only from a designated initial representation `rInit : R`. -/
def IsFixedInitEvolvableAt {n : ℕ} {R : Type*} [DecidableEq R] (sys : EvolutionarySystem n R)
    (rInit : R)
    (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool)
    (D : PMF (Cslib.BitString n)) (v : Cslib.BooleanFunction n → R → ℝ)
    (t ε δ : ℝ) (g : ℕ) : Prop :=
  ∀ f ∈ C,
    ENNReal.ofReal (1 - δ) ≤
      (evolveMarkov
        (fun r ↦ mutatorStepPMF (sys.neighborhood r ε) (v f) t r) g rInit).toOuterMeasure
        {r | 1 - ε < perf D f (sys.eval r)}

/-- Characterization of `IsFixedInitEvolvableAt`. -/
theorem isFixedInitEvolvableAt_iff {n : ℕ} {R : Type*} [DecidableEq R]
    (sys : EvolutionarySystem n R) (rInit : R)
    (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool)
    (D : PMF (Cslib.BitString n)) (v : Cslib.BooleanFunction n → R → ℝ)
    (t ε δ : ℝ) (g : ℕ) :
    IsFixedInitEvolvableAt sys rInit C D v t ε δ g ↔
      ∀ f ∈ C,
        ENNReal.ofReal (1 - δ) ≤
          (evolveMarkov
            (fun r ↦ mutatorStepPMF (sys.neighborhood r ε) (v f) t r) g rInit).toOuterMeasure
            {r | 1 - ε < perf D f (sys.eval r)} := by rfl

/-- Strictly beneficial (`no-neutral`) evolvability (`main.tex:169-170, 317`): requires convergence
under `strictMutatorStepPMF` with neutral drift forbidden. -/
def IsStrictlyBeneficialEvolvableAt {n : ℕ} {R : Type*}
    (sys : EvolutionarySystem n R)
    (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool)
    (D : PMF (Cslib.BitString n)) (v : Cslib.BooleanFunction n → R → ℝ)
    (t ε δ : ℝ) (g : ℕ) : Prop :=
  ∀ f ∈ C, ∀ r₀ : R,
    ENNReal.ofReal (1 - δ) ≤
      (evolveMarkov
        (fun r ↦ strictMutatorStepPMF (sys.neighborhood r ε) (v f) t r) g r₀).toOuterMeasure
        {r | 1 - ε < perf D f (sys.eval r)}

/-- Characterization of `IsStrictlyBeneficialEvolvableAt`. -/
theorem isStrictlyBeneficialEvolvableAt_iff {n : ℕ} {R : Type*}
    (sys : EvolutionarySystem n R)
    (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool)
    (D : PMF (Cslib.BitString n)) (v : Cslib.BooleanFunction n → R → ℝ)
    (t ε δ : ℝ) (g : ℕ) :
    IsStrictlyBeneficialEvolvableAt sys C D v t ε δ g ↔
      ∀ f ∈ C, ∀ r₀ : R,
        ENNReal.ofReal (1 - δ) ≤
          (evolveMarkov
            (fun r ↦ strictMutatorStepPMF (sys.neighborhood r ε) (v f) t r) g r₀).toOuterMeasure
            {r | 1 - ε < perf D f (sys.eval r)} := by rfl

/-! ### Six Boolean function classes and input distributions (`main.tex:121-123, 159-163, 178`) -/

/-- Monotone conjunction over support `S ⊆ Fin n`: evaluates to `true` iff `x i = true` for all
`i ∈ S` (`main.tex:121`). -/
def monotoneConjunction {n : ℕ} (S : Finset (Fin n)) : Cslib.BooleanFunction n :=
  fun x ↦ decide (∀ i ∈ S, x i = true)

/-- `monotoneConjunction S x = true` iff all bits in `S` equal `true`. -/
theorem monotoneConjunction_eq_true_iff {n : ℕ} {S : Finset (Fin n)} {x : Cslib.BitString n} :
    monotoneConjunction S x = true ↔ ∀ i ∈ S, x i = true := by
  simp only [monotoneConjunction, decide_eq_true_eq]

/-- Monotone disjunction over support `S ⊆ Fin n`: evaluates to `true` iff `x i = true` for at
least one `i ∈ S` (`main.tex:121`). -/
def monotoneDisjunction {n : ℕ} (S : Finset (Fin n)) : Cslib.BooleanFunction n :=
  fun x ↦ decide (∃ i ∈ S, x i = true)

/-- `monotoneDisjunction S x = true` iff at least one bit in `S` equals `true`. -/
theorem monotoneDisjunction_eq_true_iff {n : ℕ} {S : Finset (Fin n)} {x : Cslib.BitString n} :
    monotoneDisjunction S x = true ↔ ∃ i ∈ S, x i = true := by
  simp only [monotoneDisjunction, decide_eq_true_eq]

/-- De Morgan duality between `monotoneDisjunction` and `monotoneConjunction`. -/
theorem monotoneDisjunction_eq_not_monotoneConjunction_not {n : ℕ} (S : Finset (Fin n))
    (x : Cslib.BitString n) :
    monotoneDisjunction S x = !monotoneConjunction S (fun i ↦ !x i) := by
  rw [Bool.eq_iff_iff, monotoneDisjunction_eq_true_iff, Bool.not_eq_true',
    ← Bool.not_eq_true, monotoneConjunction_eq_true_iff]
  push Not
  simp only [Bool.not_eq_true, Bool.not_eq_false']

/-- Binary-string representation `(support, polarity)` for general conjunctions and disjunctions
with negated literals (`main.tex:123`), where `polarity i = false` represents positive literal `x_i`
and `polarity i = true` represents negated literal `¬x_i`. -/
@[ext]
structure SignedLiteralSet (n : ℕ) where
  /-- Active variable indices included in the conjunction or disjunction. -/
  support : Finset (Fin n)
  /-- Per-coordinate negation bit (`false` for positive, `true` for negated). -/
  polarity : Cslib.BitString n
  deriving DecidableEq, Fintype

instance instInhabitedSignedLiteralSet (n : ℕ) : Inhabited (SignedLiteralSet n) :=
  ⟨⟨∅, fun _ ↦ false⟩⟩

/-- General conjunction `⋀_{i ∈ L.support} (x_i ⊕ L.polarity_i)` (`main.tex:121-123`). -/
def generalConjunction {n : ℕ} (L : SignedLiteralSet n) : Cslib.BooleanFunction n :=
  fun x ↦ decide (∀ i ∈ L.support, (x i ^^ L.polarity i) = true)

/-- `generalConjunction L x = true` iff every literal in `L.support` is satisfied. -/
theorem generalConjunction_eq_true_iff {n : ℕ} {L : SignedLiteralSet n} {x : Cslib.BitString n} :
    generalConjunction L x = true ↔ ∀ i ∈ L.support, (x i ^^ L.polarity i) = true := by
  simp only [generalConjunction, decide_eq_true_eq]

/-- `generalConjunction` equals `monotoneConjunction` shifted by XOR with `L.polarity`. -/
theorem generalConjunction_eq_monotoneConjunction_xor {n : ℕ} (L : SignedLiteralSet n)
    (x : Cslib.BitString n) :
    generalConjunction L x = monotoneConjunction L.support (fun i ↦ x i ^^ L.polarity i) := by rfl

/-- General disjunction `⋁_{i ∈ L.support} (x_i ⊕ L.polarity_i)` (`main.tex:121-123`). -/
def generalDisjunction {n : ℕ} (L : SignedLiteralSet n) : Cslib.BooleanFunction n :=
  fun x ↦ decide (∃ i ∈ L.support, (x i ^^ L.polarity i) = true)

/-- `generalDisjunction L x = true` iff some literal in `L.support` is satisfied. -/
theorem generalDisjunction_eq_true_iff {n : ℕ} {L : SignedLiteralSet n} {x : Cslib.BitString n} :
    generalDisjunction L x = true ↔ ∃ i ∈ L.support, (x i ^^ L.polarity i) = true := by
  simp only [generalDisjunction, decide_eq_true_eq]

/-- When all polarity bits are `false`, `generalConjunction` reduces to `monotoneConjunction`. -/
@[simp]
theorem generalConjunction_false_polarity {n : ℕ} (S : Finset (Fin n)) :
    generalConjunction ⟨S, fun _ ↦ false⟩ = monotoneConjunction S := by
  funext x
  simp only [generalConjunction, monotoneConjunction, Bool.xor_false]

/-- When all polarity bits are `false`, `generalDisjunction` reduces to `monotoneDisjunction`. -/
@[simp]
theorem generalDisjunction_false_polarity {n : ℕ} (S : Finset (Fin n)) :
    generalDisjunction ⟨S, fun _ ↦ false⟩ = monotoneDisjunction S := by
  funext x
  simp only [generalDisjunction, monotoneDisjunction, Bool.xor_false]

/-- Parity function over support `S` (`main.tex:121`), directly recalling `Cslib.parityOn`. -/
abbrev parityOn {ι : Type*} (S : Finset ι) (x : ι → Bool) : Bool :=
  Cslib.parityOn S x

/-- Full `n`-bit parity function (`main.tex:121`), directly recalling `Cslib.parity`. -/
abbrev parity (n : ℕ) : Cslib.BooleanFunction n :=
  Cslib.parity n

/-- Full `n`-bit majority function (`main.tex:121`), directly recalling `Cslib.majority`. -/
abbrev majority (n : ℕ) : Cslib.BooleanFunction n :=
  Cslib.majority n

/-- `majority n x` evaluates to `true` iff at least half (`n / 2` in `ℝ`) of the `n` input bits
equal `true` (`main.tex:121`). -/
theorem majority_eq_true_iff_half_le_weight {n : ℕ} {x : Cslib.BitString n} :
    majority n x = true ↔ (n : ℝ) / 2 ≤ (Cslib.BitString.weight x : ℝ) := by
  rw [Cslib.majority_eq_true_iff]
  constructor
  · intro h
    have hnat : n ≤ 2 * Cslib.BitString.weight x := by omega
    have hreal : (n : ℝ) ≤ 2 * (Cslib.BitString.weight x : ℝ) := by exact_mod_cast hnat
    linarith
  · intro h
    have hreal : (n : ℝ) ≤ (2 * Cslib.BitString.weight x : ℕ) := by
      push_cast
      linarith
    have hnat : n ≤ 2 * Cslib.BitString.weight x := Nat.cast_le.mp hreal
    omega

/-- Subset-majority hypothesis over a selected variable subset `S ⊆ Fin n`, evaluating to `true` iff
at least half of the bits in `S` equal `true` (`main.tex:176-178`). -/
def majorityOn {n : ℕ} (S : Finset (Fin n)) : Cslib.BooleanFunction n :=
  fun x ↦ decide ((S.card + 1) / 2 ≤ #{i ∈ S | x i = true})

/-- `majorityOn S x = true` iff at least `(S.card + 1) / 2` coordinates in `S` equal `true`. -/
theorem majorityOn_eq_true_iff {n : ℕ} {S : Finset (Fin n)} {x : Cslib.BitString n} :
    majorityOn S x = true ↔ (S.card + 1) / 2 ≤ #{i ∈ S | x i = true} := by
  simp only [majorityOn, decide_eq_true_eq]

/-- On `Finset.univ`, `majorityOn` coincides with `majority n`. -/
@[simp]
theorem majorityOn_univ (n : ℕ) : majorityOn (univ : Finset (Fin n)) = majority n := by
  funext x
  rw [Bool.eq_iff_iff, majorityOn_eq_true_iff, Cslib.majority_eq_true_iff, card_univ,
    Fintype.card_fin]
  rfl

/-- Constant-`false` fixed initial hypothesis used in the constrained initialization experiments
(`main.tex:171`). -/
def constantFalseHypothesis (n : ℕ) : Cslib.BooleanFunction n :=
  fun _ ↦ false

@[simp]
theorem constantFalseHypothesis_apply {n : ℕ} (x : Cslib.BitString n) :
    constantFalseHypothesis n x = false := by rfl

/-- Concept class of monotone conjunctions on `n` bits (`main.tex:121`). -/
def monotoneConjunctionClass (n : ℕ) :
    Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool :=
  Set.range (@monotoneConjunction n)

/-- Membership in `monotoneConjunctionClass n`. -/
theorem mem_monotoneConjunctionClass_iff {n : ℕ} {f : Cslib.BooleanFunction n} :
    f ∈ monotoneConjunctionClass n ↔ ∃ S : Finset (Fin n), monotoneConjunction S = f := by rfl

/-- Concept class of monotone disjunctions on `n` bits (`main.tex:121`). -/
def monotoneDisjunctionClass (n : ℕ) :
    Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool :=
  Set.range (@monotoneDisjunction n)

/-- Membership in `monotoneDisjunctionClass n`. -/
theorem mem_monotoneDisjunctionClass_iff {n : ℕ} {f : Cslib.BooleanFunction n} :
    f ∈ monotoneDisjunctionClass n ↔ ∃ S : Finset (Fin n), monotoneDisjunction S = f := by rfl

/-- Concept class of general conjunctions on `n` bits (`main.tex:121-123`). -/
def generalConjunctionClass (n : ℕ) :
    Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool :=
  Set.range (@generalConjunction n)

/-- Membership in `generalConjunctionClass n`. -/
theorem mem_generalConjunctionClass_iff {n : ℕ} {f : Cslib.BooleanFunction n} :
    f ∈ generalConjunctionClass n ↔ ∃ L : SignedLiteralSet n, generalConjunction L = f := by rfl

/-- Concept class of general disjunctions on `n` bits (`main.tex:121-123`). -/
def generalDisjunctionClass (n : ℕ) :
    Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool :=
  Set.range (@generalDisjunction n)

/-- Membership in `generalDisjunctionClass n`. -/
theorem mem_generalDisjunctionClass_iff {n : ℕ} {f : Cslib.BooleanFunction n} :
    f ∈ generalDisjunctionClass n ↔ ∃ L : SignedLiteralSet n, generalDisjunction L = f := by rfl

/-- Concept class of parity functions over subsets `S ⊆ Fin n` (`main.tex:121`). -/
def parityClass (n : ℕ) :
    Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool :=
  Set.range (@parityOn (Fin n))

/-- Membership in `parityClass n`. -/
theorem mem_parityClass_iff {n : ℕ} {f : Cslib.BooleanFunction n} :
    f ∈ parityClass n ↔ ∃ S : Finset (Fin n), parityOn S = f := by rfl

/-- Singleton concept class `{majority n}` (`main.tex:121`). -/
def majorityClass (n : ℕ) :
    Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool :=
  {majority n}

/-- Membership in `majorityClass n`. -/
theorem mem_majorityClass_iff {n : ℕ} {f : Cslib.BooleanFunction n} :
    f ∈ majorityClass n ↔ f = majority n := by rfl

/-- Uniform input distribution on `n`-bit Boolean vectors (`main.tex:197`). -/
noncomputable def uniformDist (n : ℕ) : PMF (Cslib.BitString n) :=
  Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n)

/-- Unfolding identity for `uniformDist`. -/
theorem uniformDist_eq (n : ℕ) :
    uniformDist n = Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n) := by rfl

/-- Product i.i.d. `Bernoulli(p)` input distribution on `n`-bit Boolean vectors (`main.tex:163`),
built from `Cslib.Probability.PMF.coin p`. -/
noncomputable def productBernoulliDist (n : ℕ) (p : I) : PMF (Cslib.BitString n) :=
  Cslib.Probability.PMF.pi fun _ : Fin n ↦ Cslib.Probability.PMF.coin p

/-- Pointwise mass of `productBernoulliDist n p` at `x : BitString n`. -/
theorem productBernoulliDist_apply (n : ℕ) (p : I) (x : Cslib.BitString n) :
    productBernoulliDist n p x = ∏ i : Fin n, Cslib.Probability.PMF.coin p (x i) :=
  Cslib.Probability.PMF.pi_apply _ x

/-- Fair product Bernoulli sampling (`p = 1 / 2`) coincides with `uniformDist n`. -/
theorem productBernoulliDist_half_eq_uniformDist (n : ℕ) :
    productBernoulliDist n ⟨1 / 2, by constructor <;> norm_num⟩ = uniformDist n := by
  unfold productBernoulliDist uniformDist
  have hcoin : Cslib.Probability.PMF.coin ⟨1 / 2, by constructor <;> norm_num⟩ =
      Cslib.Probability.PMF.uniformOfFintype Bool :=
    Cslib.Probability.PMF.coin_eq_uniformOfFintype rfl
  rw [funext fun _ : Fin n ↦ hcoin]
  exact Cslib.Probability.PMF.pi_uniformOfFintype

/-- Biased `Bernoulli(0.75)` product distribution tested in `main.tex:163, 359`. -/
noncomputable def biasedBernoulli075Dist (n : ℕ) : PMF (Cslib.BitString n) :=
  productBernoulliDist n ⟨3 / 4, by constructor <;> norm_num⟩

/-- Representation of `biasedBernoulli075Dist` as `productBernoulliDist` at `p = 3 / 4`. -/
theorem biasedBernoulli075Dist_eq (n : ℕ) :
    biasedBernoulli075Dist n = productBernoulliDist n ⟨3 / 4, by constructor <;> norm_num⟩ := by rfl

end Papers.arxiv_2507_18666
