module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Heydari, Alysson Bessani, Kartik
   Nayak, "QScale: Probabilistic Chained Consensus for Moderate-Scale Systems",
   arXiv:2510.01536, https://arxiv.org/abs/2510.01536. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Distributions.Binomial
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli Products, Binomial Counts, and Chernoff / Hoeffding Bounds

This module establishes the discrete probabilistic primitives shared by the propagation, safety,
and liveness analyses of QScale (`arXiv:2510.01536`, Appendix C, `main.tex:959-970`):

* `bernoulliProduct ι p`: independent `Bernoulli(p)` draws indexed by a finite type `ι`, built
  directly on `Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.coin` for `p : unitInterval`.
* `bernoulliCount ω`: the number of `true` outcomes in `ω : ι → Bool`.
* Exact agreement of the pushforward of `bernoulliCount` with Mathlib's `ProbabilityTheory.binomial`
  (`bernoulliProduct_count_prob_eq_binomial`).
* Multiplicative Chernoff lower tail (Equation (1), `ineq:chernof2`, `main.tex:964`),
  multiplicative Chernoff upper tail (Equation (2), `ineq:chernof`, `main.tex:968`), and
  Hoeffding's lower tail — derived directly from `CslibFrontier.Probability.Chernoff` and
  `CslibFrontier.Probability.Concentration`.

## Main definitions

* `Papers.arxiv_2510_01536.bernoulliProduct`: product `PMF` of independent `coin p` trials.
* `Papers.arxiv_2510_01536.bernoulliCount`: count of `true` coordinates.
* `Papers.arxiv_2510_01536.bernoulliScore`: `{0, 1}` indicator score of a Boolean outcome.

## Main results

* `Papers.arxiv_2510_01536.chernoff_lower_tail`: Equation (1) (`ineq:chernof2`, `main.tex:964`).
* `Papers.arxiv_2510_01536.chernoff_upper_tail`: Equation (2) (`ineq:chernof`, `main.tex:968`).
* `Papers.arxiv_2510_01536.hoeffding_lower_tail`: Hoeffding lower tail for Bernoulli sums.
* `Papers.arxiv_2510_01536.bernoulliProduct_count_prob_eq_binomial`: exact Binomial law of
  `bernoulliCount`.
* `Papers.arxiv_2510_01536.exp_neg_lt_inv`, `Papers.arxiv_2510_01536.exp_neg_le_inv_e_mul`:
  elementary exponential reciprocal bounds used across Appendices D–G.
-/

public section

namespace Papers.arxiv_2510_01536

open scoped unitInterval ENNReal

/-! ### Bernoulli Product PMFs and Counts -/

/-- Independent `Bernoulli(p)` coin flips indexed by a finite type `ι`, built from
`Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.coin`. -/
noncomputable def bernoulliProduct (ι : Type*) [Fintype ι] (p : I) : PMF (ι → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : ι => Cslib.Probability.PMF.coin p)

/-- Characterization of `bernoulliProduct` as a `Cslib.Probability.PMF.pi` product of coins. -/
theorem bernoulliProduct_eq_pi (ι : Type*) [Fintype ι] (p : I) :
    bernoulliProduct ι p =
      Cslib.Probability.PMF.pi (fun _ : ι => Cslib.Probability.PMF.coin p) := by
  unfold bernoulliProduct
  rfl

/-- Mass of a single outcome under `bernoulliProduct`. -/
@[simp]
theorem bernoulliProduct_apply {ι : Type*} [Fintype ι] (p : I) (ω : ι → Bool) :
    (bernoulliProduct ι p) ω = ∏ i : ι, Cslib.Probability.PMF.coin p (ω i) := by
  unfold bernoulliProduct
  exact Cslib.Probability.PMF.pi_apply _ _

/-- Support characterization of `bernoulliProduct`. -/
theorem mem_support_bernoulliProduct_iff {ι : Type*} [Fintype ι] (p : I) (ω : ι → Bool) :
    ω ∈ (bernoulliProduct ι p).support ↔ ∀ i : ι, ω i ∈ (Cslib.Probability.PMF.coin p).support := by
  unfold bernoulliProduct
  exact Cslib.Probability.PMF.mem_support_pi_iff _ _

/-- The number of `true` outcomes in `ω : ι → Bool`. -/
def bernoulliCount {ι : Type*} [Fintype ι] (ω : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i => ω i = true).card

/-- Card-of-filter characterization of `bernoulliCount`. -/
theorem bernoulliCount_eq_card_filter {ι : Type*} [Fintype ι] (ω : ι → Bool) :
    bernoulliCount ω = (Finset.univ.filter fun i => ω i = true).card := by
  unfold bernoulliCount
  rfl

/-- Real `{0, 1}` indicator score of a Boolean outcome. -/
def bernoulliScore (b : Bool) : ℝ :=
  if b then 1 else 0

/-- `bernoulliScore` always takes values in `[0, 1]`. -/
theorem bernoulliScore_mem_Icc (b : Bool) : bernoulliScore b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp [bernoulliScore]

/-- The real sum of `bernoulliScore (ω i)` equals `(bernoulliCount ω : ℝ)`. -/
theorem sum_bernoulliScore_eq_count {ι : Type*} [Fintype ι] (ω : ι → Bool) :
    (∑ i : ι, bernoulliScore (ω i)) = (bernoulliCount ω : ℝ) := by
  unfold bernoulliScore bernoulliCount
  simp [Finset.sum_boole]

/-- Expected value of a single `Cslib.Probability.PMF.coin p` indicator is `(p : ℝ)`. -/
theorem coin_single_mean (p : I) :
    (∑ b : Bool, (Cslib.Probability.PMF.coin p b).toReal * bernoulliScore b) = (p : ℝ) := by
  simp [bernoulliScore, Cslib.Probability.PMF.coin_apply_toReal]

/-- Expected value of `bernoulliCount` under `bernoulliProduct ι p` is `|ι| * p`. -/
theorem bernoulliProduct_mean (ι : Type*) [Fintype ι] (p : I) :
    (∑ _i : ι, ∑ b : Bool, (Cslib.Probability.PMF.coin p b).toReal * bernoulliScore b) =
      (Fintype.card ι : ℝ) * (p : ℝ) := by
  simp only [coin_single_mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Multiplicative Chernoff & Hoeffding Bounds (Appendix C, `main.tex:959-970`) -/

/-- **Equation (1) (`ineq:chernof2`, `main.tex:964`)**: multiplicative Chernoff lower tail for a
sum of independent `Bernoulli(p)` random variables (`μ ≤ |ι| * p`, `δ ≥ 0`).
Directly applies `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`. -/
theorem chernoff_lower_tail {ι : Type*} [Fintype ι] (p : I)
    {μ δ : ℝ} (hμ : μ ≤ (Fintype.card ι : ℝ) * (p : ℝ)) (hδ : 0 ≤ δ) :
    ((bernoulliProduct ι p).toOuterMeasure
        {ω | (bernoulliCount ω : ℝ) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  have hmean :
      μ ≤ ∑ _i : ι, ∑ b : Bool,
        (Cslib.Probability.PMF.coin p b).toReal * bernoulliScore b := by
    rwa [bernoulliProduct_mean]
  have h := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (p := fun _ : ι => Cslib.Probability.PMF.coin p)
    (score := fun _ => bernoulliScore)
    (fun _ b _ => bernoulliScore_mem_Icc b) hmean hδ
  have heq : {ω : ι → Bool | (bernoulliCount ω : ℝ) ≤ (1 - δ) * μ} =
      {ω : ι → Bool | ∑ i : ι, bernoulliScore (ω i) ≤ (1 - δ) * μ} := by
    ext ω
    simp [sum_bernoulliScore_eq_count]
  rw [bernoulliProduct, heq]
  exact h

/-- **Equation (2) (`ineq:chernof`, `main.tex:968`)**: multiplicative Chernoff upper tail for a
sum of independent `Bernoulli(p)` random variables (`|ι| * p ≤ μ`, `δ ≥ 0`).
Directly applies `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`. -/
theorem chernoff_upper_tail {ι : Type*} [Fintype ι] (p : I)
    {μ δ : ℝ} (hμ : (Fintype.card ι : ℝ) * (p : ℝ) ≤ μ) (hδ : 0 ≤ δ) :
    ((bernoulliProduct ι p).toOuterMeasure
        {ω | (1 + δ) * μ ≤ (bernoulliCount ω : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  have hmean :
      ∑ _i : ι, ∑ b : Bool,
        (Cslib.Probability.PMF.coin p b).toReal * bernoulliScore b ≤ μ := by
    rwa [bernoulliProduct_mean]
  have h := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
    (p := fun _ : ι => Cslib.Probability.PMF.coin p)
    (score := fun _ => bernoulliScore)
    (fun _ b _ => bernoulliScore_mem_Icc b) hmean hδ
  have heq : {ω : ι → Bool | (1 + δ) * μ ≤ (bernoulliCount ω : ℝ)} =
      {ω : ι → Bool | (1 + δ) * μ ≤ ∑ i : ι, bernoulliScore (ω i)} := by
    ext ω
    simp [sum_bernoulliScore_eq_count]
  rw [bernoulliProduct, heq]
  exact h

/-- Hoeffding lower tail for a sum of independent `Bernoulli(p)` random variables:
`Pr(X ≤ |ι| * (p - γ)) ≤ exp(-2 * |ι| * γ^2)` for `γ ≥ 0`.
Directly applies `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`. -/
theorem hoeffding_lower_tail {ι : Type*} [Fintype ι] (p : I)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((bernoulliProduct ι p).toOuterMeasure
        {ω | (bernoulliCount ω : ℝ) ≤ (Fintype.card ι : ℝ) * ((p : ℝ) - γ)}).toReal ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * γ ^ 2) := by
  have h := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (p := fun _ : ι => Cslib.Probability.PMF.coin p)
    (score := fun _ => bernoulliScore)
    (fun _ b _ => bernoulliScore_mem_Icc b) hγ
  have heq : {ω : ι → Bool | (bernoulliCount ω : ℝ) ≤ (Fintype.card ι : ℝ) * ((p : ℝ) - γ)} =
      {ω : ι → Bool | ∑ i : ι, bernoulliScore (ω i) ≤
        (∑ _i : ι, ∑ b : Bool,
          (Cslib.Probability.PMF.coin p b).toReal * bernoulliScore b) -
          (Fintype.card ι : ℝ) * γ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sum_bernoulliScore_eq_count, bernoulliProduct_mean]
    ring_nf
  rw [bernoulliProduct, heq]
  exact h

/-! ### Exact Binomial Distribution of `bernoulliCount` -/

/-- Exact probability of a single `ω : ι → Bool` under `bernoulliProduct ι p`. -/
theorem bernoulliProduct_apply_toReal {ι : Type*} [Fintype ι] (p : I) (ω : ι → Bool) :
    ((bernoulliProduct ι p) ω).toReal =
      (p : ℝ) ^ bernoulliCount ω * (1 - (p : ℝ)) ^ (Fintype.card ι - bernoulliCount ω) := by
  classical
  unfold bernoulliProduct
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  let S : Finset ι := Finset.univ.filter (fun i => ω i = true)
  have hsplit :
      (∏ i : ι, (Cslib.Probability.PMF.coin p (ω i)).toReal) =
        (∏ i ∈ S, (Cslib.Probability.PMF.coin p (ω i)).toReal) *
        (∏ i ∈ Sᶜ, (Cslib.Probability.PMF.coin p (ω i)).toReal) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have hS : (∏ i ∈ S, (Cslib.Probability.PMF.coin p (ω i)).toReal) = (p : ℝ) ^ S.card := by
    calc ∏ i ∈ S, (Cslib.Probability.PMF.coin p (ω i)).toReal
        = ∏ _i ∈ S, (p : ℝ) := Finset.prod_congr rfl fun i hi => by
            have hω : ω i = true := (Finset.mem_filter.mp hi).2
            simp [hω, Cslib.Probability.PMF.coin_apply_toReal]
      _ = (p : ℝ) ^ S.card := Finset.prod_const _
  have hSc :
      (∏ i ∈ Sᶜ, (Cslib.Probability.PMF.coin p (ω i)).toReal) = (1 - (p : ℝ)) ^ Sᶜ.card := by
    calc ∏ i ∈ Sᶜ, (Cslib.Probability.PMF.coin p (ω i)).toReal
        = ∏ _i ∈ Sᶜ, (1 - (p : ℝ)) := Finset.prod_congr rfl fun i hi => by
            have hω : ω i = false := by
              have hnot := Finset.mem_compl.mp hi
              cases hval : ω i
              · rfl
              · exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hval⟩)
            simp [hω, Cslib.Probability.PMF.coin_apply_toReal]
      _ = (1 - (p : ℝ)) ^ Sᶜ.card := Finset.prod_const _
  rw [hS, hSc, Finset.card_compl]
  rfl

/-- Exact Binomial mass formula for `bernoulliCount` under `bernoulliProduct ι p`, matching
Mathlib's canonical `ProbabilityTheory.binomial` (`Mathlib.Probability.Distributions.Binomial`). -/
theorem bernoulliProduct_count_prob_eq_binomial {ι : Type*} [Fintype ι] (p : I) (k : ℕ) :
    ((bernoulliProduct ι p).toOuterMeasure {ω | bernoulliCount ω = k}).toReal =
      (ProbabilityTheory.binomial (Fintype.card ι) p).real {k} := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    ProbabilityTheory.binomial_real_singleton]
  trans ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => bernoulliCount ω = k),
      ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card ι - k))
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hk : bernoulliCount ω = k
    · simp only [Set.mem_ofPred_eq, hk, ↓reduceIte]
      rw [bernoulliProduct_apply_toReal, hk]
    · simp only [Set.mem_ofPred_eq, hk, ↓reduceIte]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard :
      (Finset.univ.filter (fun ω : ι → Bool => bernoulliCount ω = k)).card =
        (Fintype.card ι).choose k := by
    let e : (ι → Bool) ≃ Finset ι :=
      { toFun := fun ω => Finset.univ.filter (fun i => ω i = true)
        invFun := fun S i => decide (i ∈ S)
        left_inv := fun ω => by
          funext i
          cases h : ω i <;> simp [h]
        right_inv := fun S => by
          ext i
          simp }
    have hbij :
        (Finset.univ.filter (fun ω : ι → Bool => bernoulliCount ω = k)).card =
          (Finset.univ.filter (fun S : Finset ι => S.card = k)).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact hω
      · intro ω₁ _ ω₂ _ h
        exact e.injective h
      · intro S hS
        refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        change (e (e.symm S)).card = k
        rw [e.apply_symm_apply]
        exact hS
    rw [hbij]
    have hps :
        (Finset.univ.filter (fun S : Finset ι => S.card = k)) =
          Finset.powersetCard k (Finset.univ : Finset ι) := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hps, Finset.card_powersetCard, Finset.card_univ]
  rw [hcard]
  ring

/-! ### Elementary Exponential Reciprocal Bounds -/

/-- For every `x > 0`, `exp (-x) < 1 / x` (used in `main.tex:1009, 1461, 1504`). -/
theorem exp_neg_lt_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 / x := by
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ hx (by linarith [Real.add_one_le_exp x])

/-- For every `x > 0`, `exp (-x) ≤ 1 / (exp 1 * x)` (follows from `e^x = e * e^(x-1) ≥ e * x`). -/
theorem exp_neg_le_inv_e_mul {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 1 / (Real.exp 1 * x) := by
  have h1 : Real.exp 1 * x ≤ Real.exp x := by
    have h := Real.add_one_le_exp (x - 1)
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
    calc Real.exp 1 * x = Real.exp 1 * (x - 1 + 1) := by ring
      _ ≤ Real.exp 1 * Real.exp (x - 1) := hmul
      _ = Real.exp (1 + (x - 1)) := (Real.exp_add 1 (x - 1)).symm
      _ = Real.exp x := by ring_nf
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) h1

end Papers.arxiv_2510_01536
