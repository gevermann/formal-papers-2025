module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Reza Deylam Salehi, Vijith Kumar
   Kizhakke Purakkal, Derya Malak, "Non-Linear Function Computation Broadcast", arXiv:2502.13688
   (v1), https://arxiv.org/abs/2502.13688v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Achievability
public import Papers.arxiv_2502_13688.CharacteristicGraph

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Achievability for Computation Broadcast (Theorem 1)

This module formalizes operational $n$-block computation broadcast codes and proves the full
operational achievability coding theorem for Theorem 1 of Deylam Salehi, Kizhakke Purakkal, and
Malak,
*Non-Linear Function Computation Broadcast* (`arXiv:2502.13688v1`), under standard Lean axioms.

Given a $K$-user computation broadcast model `B : BroadcastModel K X S Z` and a valid maximal
independent set (MIS) test channel `P_XW : PMF (X × Finset X)` satisfying
`B.IsValidMISChannel P_XW`, every rate $R$ strictly exceeding
$\max_{i \in K} I_q(X; W \mid \mathcal{S}_i)$ is operationally achievable via compress-and-bin
random coding with strong typicality encoding, uniform random binning, joint typicality decoding,
and exact coordinatewise MIS demand recovery.

## Main declarations

- `Papers.arxiv_2502_13688.BroadcastCode`
- `Papers.arxiv_2502_13688.BroadcastCode.errorProb`,
  `Papers.arxiv_2502_13688.BroadcastCode.errorProb_nonneg`,
  `Papers.arxiv_2502_13688.BroadcastCode.errorProb_le_one`
- `Papers.arxiv_2502_13688.BroadcastModel.IsAchievableRate`,
  `Papers.arxiv_2502_13688.BroadcastModel.isAchievableRate_iff`
- `Papers.arxiv_2502_13688.BroadcastModel.isAchievableRate_of_isValidMISChannel`

## Source correspondence

- `main_V_online.tex`, Section IV:
  - Theorem 1: `BroadcastCode`, `BroadcastCode.errorProb`,
    `BroadcastModel.IsAchievableRate`, `BroadcastModel.isAchievableRate_of_isValidMISChannel`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2502_13688

/-! ### 1. Operational $n$-block computation broadcast codes and achievable rates -/

section OperationalCodes

variable {K X : Type*} {S Z : K → Type*}

/-- An operational `(n, M)` computation broadcast code for `B`: an encoder maps length-$n$ source
blocks `Fin n → X` to a broadcast message index in `Fin M`, and each user `i : K` decodes its
length-$n$ demand block `Fin n → Z i` from the broadcast index and its length-$n$ side-information
block `Fin n → S i`. -/
structure BroadcastCode (B : BroadcastModel K X S Z) (n M : ℕ) where
  /-- Broadcast encoder mapping a length-$n$ source block to a message index in `Fin M`. -/
  enc : (Fin n → X) → Fin M
  /-- Per-user decoder mapping the broadcast message and user side information to a demand block. -/
  dec : ∀ i : K, Fin M → (Fin n → S i) → (Fin n → Z i)

/-- The block error probability of user `i : K` under an operational `(n, M)` broadcast code `C`
on `B`: the probability under the i.i.d. block law `(B.blockModel n).pmf` that user `i`'s decoded
block differs from its true demand block `(B.blockModel n).demand i x`. -/
def BroadcastCode.errorProb [Fintype X] [∀ i, DecidableEq (Z i)]
    {B : BroadcastModel K X S Z} {n M : ℕ} (C : BroadcastCode B n M) (i : K) : ℝ :=
  ∑ x : Fin n → X,
    if C.dec i (C.enc x) ((B.blockModel n).sideInfo i x) ≠ (B.blockModel n).demand i x then
      ((B.blockModel n).pmf x).toReal
    else 0

/-- Definitional unfolding of `BroadcastCode.errorProb`. -/
lemma BroadcastCode.errorProb_def [Fintype X] [∀ i, DecidableEq (Z i)]
    {B : BroadcastModel K X S Z} {n M : ℕ} (C : BroadcastCode B n M) (i : K) :
    C.errorProb i =
      ∑ x : Fin n → X,
        if C.dec i (C.enc x) ((B.blockModel n).sideInfo i x) ≠ (B.blockModel n).demand i x then
          ((B.blockModel n).pmf x).toReal
        else 0 := by rfl

/-- The block error probability of every user is nonnegative. -/
theorem BroadcastCode.errorProb_nonneg [Fintype X] [∀ i, DecidableEq (Z i)]
    {B : BroadcastModel K X S Z} {n M : ℕ} (C : BroadcastCode B n M) (i : K) :
    0 ≤ C.errorProb i := by
  rw [BroadcastCode.errorProb_def]
  exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- The block error probability of every user is at most `1`. -/
theorem BroadcastCode.errorProb_le_one [Fintype X] [∀ i, DecidableEq (Z i)]
    {B : BroadcastModel K X S Z} {n M : ℕ} (C : BroadcastCode B n M) (i : K) :
    C.errorProb i ≤ 1 := by
  rw [BroadcastCode.errorProb_def, ← ((B.blockModel n).pmf).sum_toReal_eq_one]
  exact Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- A base-`B.base` communication rate `R` is operationally achievable on `B` if for every `ε > 0`
and all sufficiently large blocklengths `n`, there exists a nonempty `(n, M)` broadcast code of
rate $\frac{1}{n}\log_q M \le R$ whose block error probability at every user `i : K` is strictly
less than `ε`. -/
def BroadcastModel.IsAchievableRate [Fintype X] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ (M : ℕ) (C : BroadcastCode B n M),
      0 < M ∧
      Real.log (M : ℝ) / Real.log (B.base : ℝ) ≤ (n : ℝ) * R ∧
      ∀ i : K, C.errorProb i < ε

/-- Definitional unfolding of `BroadcastModel.IsAchievableRate`. -/
lemma BroadcastModel.isAchievableRate_def [Fintype X] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) (R : ℝ) :
    B.IsAchievableRate R =
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ (M : ℕ) (C : BroadcastCode B n M),
          0 < M ∧
          Real.log (M : ℝ) / Real.log (B.base : ℝ) ≤ (n : ℝ) * R ∧
          ∀ i : K, C.errorProb i < ε) := by rfl

/-- Logical equivalence for `BroadcastModel.IsAchievableRate`. -/
@[simp, grind =] theorem BroadcastModel.isAchievableRate_iff [Fintype X] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) (R : ℝ) :
    B.IsAchievableRate R ↔
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ (M : ℕ) (C : BroadcastCode B n M),
          0 < M ∧
          Real.log (M : ℝ) / Real.log (B.base : ℝ) ≤ (n : ℝ) * R ∧
          ∀ i : K, C.errorProb i < ε := by rfl

end OperationalCodes

/-! ### 2. Strong typicality, LLN, probability bounds, and marginal closure -/

section StrongTypicality

private lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

private def strongTypical {α : Type*} [DecidableEq α]
    (μ : PMF α) (n : ℕ) (δ : ℝ) (a : Fin n → α) : Prop :=
  ∀ x : α,
    |((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) / (n : ℝ) - (μ x).toReal| ≤ δ ∧
      (μ x = 0 → ∀ t : Fin n, a t ≠ x)

private lemma strongTypical_nonneg_delta {α : Type*} [DecidableEq α]
    {μ : PMF α} {n : ℕ} {δ : ℝ} {a : Fin n → α} (ha : strongTypical μ n δ a) : 0 ≤ δ := by
  obtain ⟨x, _⟩ := μ.support_nonempty
  exact le_trans (abs_nonneg _) (ha x).1

private lemma strongTypical_ne_zero {α : Type*} [DecidableEq α]
    {μ : PMF α} {n : ℕ} {δ : ℝ} {a : Fin n → α} (ha : strongTypical μ n δ a) (t : Fin n) :
    μ (a t) ≠ 0 :=
  fun h0 ↦ (ha (a t)).2 h0 t rfl

private lemma strongTypical_pos_toReal {α : Type*} [DecidableEq α]
    {μ : PMF α} {n : ℕ} {δ : ℝ} {a : Fin n → α} (ha : strongTypical μ n δ a) (t : Fin n) :
    0 < (μ (a t)).toReal :=
  ENNReal.toReal_pos (strongTypical_ne_zero ha t) (μ.apply_ne_top (a t))

private lemma strongTypical_pi_pos_toReal {α : Type*} [DecidableEq α]
    {μ : PMF α} {n : ℕ} {δ : ℝ} {a : Fin n → α} (ha : strongTypical μ n δ a) :
    0 < (PMF.pi (fun _ : Fin n ↦ μ) a).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_pos fun t _ ↦ strongTypical_pos_toReal ha t

private lemma strongTypical_lln {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF α) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    [DecidablePred (strongTypical μ n δ)] :
    (∑ a : Fin n → α,
        if strongTypical μ n δ a then 0 else (PMF.pi (fun _ : Fin n ↦ μ) a).toReal) ≤
      (Fintype.card α : ℝ) / ((n : ℝ) * δ ^ 2) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let μn : PMF (Fin n → α) := PMF.pi fun _ : Fin n ↦ μ
  let dev : α → (Fin n → α) → ℝ := fun x a ↦
    |((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) / (n : ℝ) - (μ x).toReal|
  have hpt : ∀ a : Fin n → α,
      (if strongTypical μ n δ a then 0 else (μn a).toReal) ≤
        ∑ x : α, if δ < dev x a then (μn a).toReal else 0 := fun a ↦ by
    split_ifs with htyp
    · exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    · by_cases hzero : ∃ t : Fin n, μ (a t) = 0
      · obtain ⟨t, ht⟩ := hzero
        have hμ0 : (μn a).toReal = 0 := by
          simp only [μn, PMF.pi_apply, ENNReal.toReal_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
        rw [hμ0]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> exact le_rfl
      · push Not at hzero
        have hbad : ∃ x : α, δ < dev x a := by
          by_contra hgood
          push Not at hgood
          exact htyp fun x ↦ ⟨hgood x, fun hx0 t hat ↦ hzero t (hat.symm ▸ hx0)⟩
        obtain ⟨x, hx⟩ := hbad
        calc (μn a).toReal
            = if δ < dev x a then (μn a).toReal else 0 :=
              (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm
          _ ≤ ∑ x' : α, if δ < dev x' a then (μn a).toReal else 0 :=
              Finset.single_le_sum
                (f := fun x' : α ↦ if δ < dev x' a then (μn a).toReal else 0)
                (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                (Finset.mem_univ x)
  have hcoord : ∀ x : α,
      (∑ a : Fin n → α, if δ < dev x a then (μn a).toReal else 0) ≤
        1 / ((n : ℝ) * δ ^ 2) := fun x ↦ by
    let g : α → ℝ := fun u ↦ (if u = x then 1 else 0) - (μ x).toReal
    have hmean : ∑ u : α, (μ u).toReal * g u = 0 := by
      have h1 : ∑ u : α, (μ u).toReal * (if u = x then (1 : ℝ) else 0) = (μ x).toReal := by
        simp [mul_ite]
      calc ∑ u : α, (μ u).toReal * g u
          = (∑ u : α, (μ u).toReal * (if u = x then (1 : ℝ) else 0)) -
              (∑ u : α, (μ u).toReal) * (μ x).toReal := by
            simp_rw [g, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (μ x).toReal - 1 * (μ x).toReal := by rw [h1, μ.sum_toReal_eq_one]
        _ = 0 := by ring
    have hvar := sum_pi_centered_sq n μ hmean
    have hg_sq : ∀ u : α, (g u) ^ 2 ≤ 1 := fun u ↦ by
      have h0 : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
      have h1 : (μ x).toReal ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)).trans_eq
          μ.sum_toReal_eq_one
      dsimp only [g]
      split_ifs <;> nlinarith
    have hvar_le : ∑ u : α, (μ u).toReal * (g u) ^ 2 ≤ 1 :=
      (Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (hg_sq u) ENNReal.toReal_nonneg).trans_eq
        (by simp [μ.sum_toReal_eq_one])
    have hmarkov : ∀ a : Fin n → α,
        (if δ < dev x a then (μn a).toReal else 0) * ((n : ℝ) * δ) ^ 2 ≤
          (μn a).toReal * (∑ t : Fin n, g (a t)) ^ 2 := fun a ↦ by
      split_ifs with hgt
      · have hsum_g : ∑ t : Fin n, g (a t) =
            (n : ℝ) * (((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) / (n : ℝ) -
              (μ x).toReal) := by
          have hcard : (∑ t : Fin n, if a t = x then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) := by
            simp [Finset.sum_boole]
          simp only [g, Finset.sum_sub_distrib, hcard, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
        have hsq : ((n : ℝ) * δ) ^ 2 ≤ (∑ t : Fin n, g (a t)) ^ 2 := by
          rw [hsum_g, mul_pow, mul_pow, ← sq_abs (((Finset.univ.filter _).card : ℝ) / (n : ℝ) - _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hgt.le 2) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      · rw [zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hsum_le :
        (∑ a : Fin n → α, if δ < dev x a then (μn a).toReal else 0) * ((n : ℝ) * δ) ^ 2 ≤
          (n : ℝ) := by
      calc (∑ a : Fin n → α, if δ < dev x a then (μn a).toReal else 0) * ((n : ℝ) * δ) ^ 2
          = ∑ a : Fin n → α, (if δ < dev x a then (μn a).toReal else 0) * ((n : ℝ) * δ) ^ 2 :=
            Finset.sum_mul ..
        _ ≤ ∑ a : Fin n → α, (μn a).toReal * (∑ t : Fin n, g (a t)) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ hmarkov a
        _ = (n : ℝ) * ∑ u : α, (μ u).toReal * (g u) ^ 2 := hvar
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hvar_le hn_pos.le
        _ = (n : ℝ) := mul_one _
    rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]
    refine le_of_mul_le_mul_right ?_ hn_pos
    calc (∑ a : Fin n → α, if δ < dev x a then (μn a).toReal else 0) * ((n : ℝ) * δ ^ 2) *
            (n : ℝ)
        = (∑ a : Fin n → α, if δ < dev x a then (μn a).toReal else 0) * ((n : ℝ) * δ) ^ 2 := by
          ring
      _ ≤ (n : ℝ) := hsum_le
      _ = 1 * (n : ℝ) := (one_mul _).symm
  calc (∑ a : Fin n → α, if strongTypical μ n δ a then 0 else (μn a).toReal)
      ≤ ∑ a : Fin n → α, ∑ x : α, if δ < dev x a then (μn a).toReal else 0 :=
        Finset.sum_le_sum fun a _ ↦ hpt a
    _ = ∑ x : α, ∑ a : Fin n → α, if δ < dev x a then (μn a).toReal else 0 := Finset.sum_comm
    _ ≤ ∑ _x : α, (1 / ((n : ℝ) * δ ^ 2)) := Finset.sum_le_sum fun x _ ↦ hcoord x
    _ = (Fintype.card α : ℝ) / ((n : ℝ) * δ ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private def logBound {α : Type*} [Fintype α] (μ : PMF α) : ℝ :=
  ∑ x : α, if μ x = 0 then 0 else |Real.log (μ x).toReal|

private lemma logBound_nonneg {α : Type*} [Fintype α] (μ : PMF α) : 0 ≤ logBound μ :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]

private lemma strongTypical_log_pi_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {μ : PMF α} {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {a : Fin n → α}
    (ha : strongTypical μ n δ a) :
    |Real.log (PMF.pi (fun _ : Fin n ↦ μ) a).toReal -
        (-(n : ℝ) * pmfShannonEntropyReal μ)| ≤ (n : ℝ) * δ * logBound μ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog_pi : Real.log (PMF.pi (fun _ : Fin n ↦ μ) a).toReal =
      ∑ x : α, ((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) *
        Real.log (μ x).toReal := by
    rw [PMF.pi_apply, ENNReal.toReal_prod,
      Real.log_prod fun t _ ↦ (strongTypical_pos_toReal ha t).ne']
    rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hconst : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ a t = x), Real.log (μ (a t)).toReal =
        ∑ _t ∈ Finset.univ.filter (fun t : Fin n ↦ a t = x), Real.log (μ x).toReal :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hent : -(n : ℝ) * pmfShannonEntropyReal μ =
      ∑ x : α, ((n : ℝ) * (μ x).toReal) * Real.log (μ x).toReal := by
    rw [pmfShannonEntropyReal_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring
  rw [hlog_pi, hent, ← Finset.sum_sub_distrib]
  calc |∑ x : α, (((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) * Real.log (μ x).toReal -
          ((n : ℝ) * (μ x).toReal) * Real.log (μ x).toReal)|
      ≤ ∑ x : α, |((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) * Real.log (μ x).toReal -
          ((n : ℝ) * (μ x).toReal) * Real.log (μ x).toReal| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x : α, (n : ℝ) * δ * (if μ x = 0 then 0 else |Real.log (μ x).toReal|) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx0 : μ x = 0
        · have hcard0 : (Finset.univ.filter fun t : Fin n ↦ a t = x).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun t _ ↦ (ha x).2 hx0 t
          simp [hx0, hcard0]
        · simp only [hx0, ↓reduceIte, ← sub_mul, abs_mul]
          have hdiff :
              |((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) -
                (n : ℝ) * (μ x).toReal| ≤ (n : ℝ) * δ := by
            have heq : ((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) -
                (n : ℝ) * (μ x).toReal =
                (n : ℝ) * (((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) / (n : ℝ) -
                  (μ x).toReal) := by
              field_simp [hn_pos.ne']
            rw [heq, abs_mul, abs_of_pos hn_pos]
            exact mul_le_mul_of_nonneg_left (ha x).1 hn_pos.le
          exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    _ = (n : ℝ) * δ * logBound μ := by rw [← Finset.mul_sum, logBound]

private lemma strongTypical_pi_lower {α : Type*} [Fintype α] [DecidableEq α]
    {μ : PMF α} {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {a : Fin n → α}
    (ha : strongTypical μ n δ a) :
    Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μ + δ * logBound μ)) ≤
      (PMF.pi (fun _ : Fin n ↦ μ) a).toReal := by
  have hlog := (abs_sub_le_iff.mp (strongTypical_log_pi_bounds hn ha)).2
  calc Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μ + δ * logBound μ))
      ≤ Real.exp (Real.log (PMF.pi (fun _ : Fin n ↦ μ) a).toReal) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (PMF.pi (fun _ : Fin n ↦ μ) a).toReal := Real.exp_log (strongTypical_pi_pos_toReal ha)

private lemma strongTypical_pi_upper {α : Type*} [Fintype α] [DecidableEq α]
    {μ : PMF α} {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {a : Fin n → α}
    (ha : strongTypical μ n δ a) :
    (PMF.pi (fun _ : Fin n ↦ μ) a).toReal ≤
      Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μ - δ * logBound μ)) := by
  have hlog := (abs_sub_le_iff.mp (strongTypical_log_pi_bounds hn ha)).1
  calc (PMF.pi (fun _ : Fin n ↦ μ) a).toReal
      = Real.exp (Real.log (PMF.pi (fun _ : Fin n ↦ μ) a).toReal) :=
        (Real.exp_log (strongTypical_pi_pos_toReal ha)).symm
    _ ≤ Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μ - δ * logBound μ)) :=
        Real.exp_le_exp.mpr (by linarith)

private lemma strongTypical_map {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] {μ : PMF α} {n : ℕ} {δ : ℝ} {a : Fin n → α}
    (ha : strongTypical μ n δ a) (f : α → β) :
    strongTypical (μ.map f) n ((Fintype.card α : ℝ) * δ) (f ∘ a) := by
  have hδ0 : 0 ≤ δ := strongTypical_nonneg_delta ha
  intro y
  let Fy : Finset α := Finset.univ.filter fun x : α ↦ f x = y
  refine ⟨?_, ?_⟩
  · have hcard : ((Finset.univ.filter fun t : Fin n ↦ f (a t) = y).card : ℝ) =
        ∑ x ∈ Fy, ((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) := by
      have hbi : (Finset.univ.filter fun t : Fin n ↦ f (a t) = y) =
          Fy.biUnion fun x ↦ Finset.univ.filter fun t : Fin n ↦ a t = x := by
        ext t
        simp [Fy]
      have hdisj : (Fy : Set α).PairwiseDisjoint
          fun x ↦ Finset.univ.filter fun t : Fin n ↦ a t = x := by
        intro x₁ _ x₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
          true_and]
        intro t h1 h2
        exact hne (h1.symm.trans h2)
      have hnat : (Finset.univ.filter fun t : Fin n ↦ f (a t) = y).card =
          ∑ x ∈ Fy, (Finset.univ.filter fun t : Fin n ↦ a t = x).card := by
        rw [hbi, Finset.card_biUnion hdisj]
      exact_mod_cast hnat
    have hmap : ((μ.map f) y).toReal = ∑ x ∈ Fy, (μ x).toReal := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
        split_ifs <;> [exact μ.apply_ne_top _; exact ENNReal.zero_ne_top]]
      have hcongr : (∑ x : α, (@ite ℝ≥0∞ (y = f x) (Classical.propDecidable _) (μ x) 0).toReal) =
          ∑ x : α, if f x = y then (μ x).toReal else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by
          by_cases h : f x = y
          · simp [h]
          · have h' : y ≠ f x := Ne.symm h
            simp [h, h']
      rw [hcongr, ← Finset.sum_filter]
    rw [Function.comp_def, hcard, hmap, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc |∑ x ∈ Fy, (((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) / (n : ℝ) -
            (μ x).toReal)|
        ≤ ∑ x ∈ Fy, |((Finset.univ.filter fun t : Fin n ↦ a t = x).card : ℝ) / (n : ℝ) -
            (μ x).toReal| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _x ∈ Fy, δ := Finset.sum_le_sum fun x _ ↦ (ha x).1
      _ = (Fy.card : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card α : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ Fy) hδ0
  · intro hy0 t hfat
    have hμ0 : μ (a t) = 0 := by
      rw [PMF.map_apply] at hy0
      simpa [hfat.symm] using tsum_eq_zero_iff.mp hy0 (a t)
    exact strongTypical_ne_zero ha t hμ0

private lemma piSplit_toReal_local {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal
  rw [hk]

private lemma sum_pi_eval_mul_local {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi (fun _ : ι ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i} → α),
      (PMF.pi (fun _ : ι ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal_local μ i a rest]
    ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k // k ≠ i} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pi_pair_eq_uniform {M₁ M₀ : ℕ} [Nonempty (Fin M₀)] {l l' : Fin M₁}
    (hne : l ≠ l') :
    (∑ b : Fin M₁ → Fin M₀,
        (PMF.pi (fun _ : Fin M₁ ↦ PMF.uniformFintype (Fin M₀)) b).toReal *
          (if b l = b l' then (1 : ℝ) else 0)) = 1 / (M₀ : ℝ) := by
  let u : PMF (Fin M₀) := PMF.uniformFintype (Fin M₀)
  let eqv1 := (Equiv.piSplitAt l' (fun _ : Fin M₁ ↦ Fin M₀)).symm
  let l₀ : {k : Fin M₁ // k ≠ l'} := ⟨l, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : Fin M₀) (rest : {k : Fin M₁ // k ≠ l'} → Fin M₀),
      (PMF.pi (fun _ : Fin M₁ ↦ u) (eqv1 (a, rest))).toReal *
          (if eqv1 (a, rest) l = eqv1 (a, rest) l' then (1 : ℝ) else 0) =
        (u a).toReal * ((PMF.pi (fun _ : {k // k ≠ l'} ↦ u) rest).toReal *
          (if rest l₀ = a then (1 : ℝ) else 0)) := fun a rest ↦ by
    have h1 : eqv1 (a, rest) l' = a := by simp [eqv1]
    have h2 : eqv1 (a, rest) l = rest l₀ := by simp [eqv1, l₀, hne]
    rw [h1, h2, piSplit_toReal_local u l' a rest]
    ring
  dsimp only [u] at hs1
  simp_rw [hs1, ← Finset.mul_sum]
  have hu : ∀ a : Fin M₀, (u a).toReal = 1 / (M₀ : ℝ) := fun a ↦ by
    simp [u, PMF.uniformFintype_apply, one_div]
  have hinner : ∀ a : Fin M₀,
      (∑ rest : {k : Fin M₁ // k ≠ l'} → Fin M₀,
          (PMF.pi (fun _ : {k // k ≠ l'} ↦ u) rest).toReal *
            (if rest l₀ = a then (1 : ℝ) else 0)) = 1 / (M₀ : ℝ) := fun a ↦ by
    rw [sum_pi_eval_mul_local u (fun b : Fin M₀ ↦ if b = a then (1 : ℝ) else 0) l₀]
    simp [mul_ite, hu a]
  dsimp only [u] at hinner
  simp_rw [hinner, ← Finset.sum_mul, (PMF.uniformFintype (Fin M₀)).sum_toReal_eq_one, one_mul]

private lemma sum_pi_prod_snd {α β : Type*} [Finite α] [Fintype β]
    (μ : PMF (α × β)) (n : ℕ) (x : Fin n → α) :
    (∑ w : Fin n → β, (PMF.pi (fun _ : Fin n ↦ μ) (fun t ↦ (x t, w t))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) x).toReal := by
  classical
  have := Fintype.ofFinite α
  have hmap : (PMF.pi (fun _ : Fin n ↦ μ)).map (fun xw t ↦ (xw t).1) =
      PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) :=
    pmf_pi_map_coord (fun _ : Fin n ↦ μ) (fun _ ↦ Prod.fst)
  rw [← hmap, PMF.map_apply, tsum_fintype]
  let eqv : ((Fin n → α) × (Fin n → β)) ≃ (Fin n → α × β) :=
    { toFun := fun p t ↦ (p.1 t, p.2 t)
      invFun := fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hite : ∀ x' : Fin n → α,
      (∑ w : Fin n → β, @ite ℝ≥0∞ (x = fun t ↦ (eqv (x', w) t).1) (Classical.propDecidable _)
          (PMF.pi (fun _ : Fin n ↦ μ) (eqv (x', w))) 0) =
        if x' = x then ∑ w : Fin n → β, PMF.pi (fun _ : Fin n ↦ μ) (fun t ↦ (x t, w t))
        else 0 := fun x' ↦ by
    by_cases h : x' = x
    · subst h
      simp [eqv]
    · have h' : x ≠ x' := Ne.symm h
      simp [eqv, h, h']
  simp_rw [hite]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [ENNReal.toReal_sum fun w _ ↦ (PMF.pi (fun _ : Fin n ↦ μ)).apply_ne_top _]

end StrongTypicality

/-! ### 3. Covering bound, packing bound, and coordinatewise MIS decoding -/

section CoveringAndPacking

private lemma covering_expectation_bound
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : PMF (α × β)) {n M₁ : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    [DecidablePred (strongTypical μ n δ)] :
    let μX : PMF α := μ.map Prod.fst
    let μW : PMF β := μ.map Prod.snd
    let μXn : PMF (Fin n → α) := PMF.pi fun _ : Fin n ↦ μX
    let μWn : PMF (Fin n → β) := PMF.pi fun _ : Fin n ↦ μW
    let P_C : PMF (Fin M₁ → (Fin n → β)) := PMF.pi fun _ : Fin M₁ ↦ μWn
    let C_α : ℝ := (Fintype.card (α × β) : ℝ)
    let c₁ : ℝ := logBound μ + C_α * (logBound μX + logBound μW)
    let I_nat : ℝ := pmfShannonEntropyReal μX + pmfShannonEntropyReal μW - pmfShannonEntropyReal μ
    (∑ C : Fin M₁ → (Fin n → β), (P_C C).toReal *
        ∑ x : Fin n → α,
          if ∀ l : Fin M₁, ¬ strongTypical μ n δ (fun t ↦ (x t, C l t)) then (μXn x).toReal
          else 0) ≤
      2 * C_α / ((n : ℝ) * δ ^ 2) +
        Real.exp (-((M₁ : ℝ) / 2) * Real.exp (-(n : ℝ) * (I_nat + c₁ * δ))) := by
  classical
  intro μX μW μXn μWn P_C C_α c₁ I_nat
  let μn : PMF (Fin n → α × β) := PMF.pi fun _ : Fin n ↦ μ
  let v : ℝ := Real.exp (-(n : ℝ) * (I_nat + c₁ * δ))
  let q_cov : (Fin n → α) → ℝ := fun x ↦
    ∑ w : Fin n → β, if strongTypical μ n δ (fun t ↦ (x t, w t)) then (μWn w).toReal else 0
  let p_typ : (Fin n → α) → ℝ := fun x ↦
    ∑ w : Fin n → β,
      if strongTypical μ n δ (fun t ↦ (x t, w t)) then (μn (fun t ↦ (x t, w t))).toReal else 0
  have hratio : ∀ (x : Fin n → α) (w : Fin n → β),
      strongTypical μ n δ (fun t ↦ (x t, w t)) →
        v * (μn (fun t ↦ (x t, w t))).toReal ≤ (μWn w).toReal * (μXn x).toReal := fun x w hxw ↦ by
    have hupper := strongTypical_pi_upper hn hxw
    have hlowX := strongTypical_pi_lower hn (strongTypical_map hxw Prod.fst)
    have hlowW := strongTypical_pi_lower hn (strongTypical_map hxw Prod.snd)
    have hexp_eq :
        v * Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μ - δ * logBound μ)) =
          Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μW + (C_α * δ) * logBound μW)) *
            Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μX + (C_α * δ) * logBound μX)) := by
      simp only [v, I_nat, c₁, ← Real.exp_add]
      congr 1; ring
    calc v * (μn (fun t ↦ (x t, w t))).toReal
        ≤ v * Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μ - δ * logBound μ)) :=
          mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μW + (C_α * δ) * logBound μW)) *
            Real.exp (-(n : ℝ) * (pmfShannonEntropyReal μX + (C_α * δ) * logBound μX)) := hexp_eq
      _ ≤ (μWn w).toReal * (μXn x).toReal :=
          mul_le_mul hlowW hlowX (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hq_ge : ∀ x : Fin n → α, v * p_typ x ≤ q_cov x * (μXn x).toReal := fun x ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ ↦ by split_ifs with hxw <;> [exact hratio x w hxw; simp]
  have hswap :
      (∑ C : Fin M₁ → (Fin n → β), (P_C C).toReal *
          ∑ x : Fin n → α,
            if ∀ l : Fin M₁, ¬ strongTypical μ n δ (fun t ↦ (x t, C l t)) then (μXn x).toReal
            else 0) =
        ∑ x : Fin n → α, (μXn x).toReal * (1 - q_cov x) ^ M₁ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hprod :
        (1 - q_cov x) ^ M₁ =
          ∑ C : Fin M₁ → (Fin n → β),
            (P_C C).toReal *
              (if ∀ l : Fin M₁, ¬ strongTypical μ n δ (fun t ↦ (x t, C l t)) then (1 : ℝ)
               else 0) := by
      have hfactor : 1 - q_cov x =
          ∑ w : Fin n → β,
            (μWn w).toReal *
              (if strongTypical μ n δ (fun t ↦ (x t, w t)) then (0 : ℝ) else 1) := by
        have hsplit : q_cov x +
            (∑ w : Fin n → β,
              (μWn w).toReal *
                (if strongTypical μ n δ (fun t ↦ (x t, w t)) then (0 : ℝ) else 1)) = 1 := by
          calc q_cov x + _
              = ∑ w : Fin n → β, (μWn w).toReal := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
            _ = 1 := μWn.sum_toReal_eq_one
        linarith
      calc (1 - q_cov x) ^ M₁
          = ∏ _l : Fin M₁,
              (∑ w : Fin n → β,
                (μWn w).toReal *
                  (if strongTypical μ n δ (fun t ↦ (x t, w t)) then (0 : ℝ) else 1)) := by
            rw [← hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ C : Fin M₁ → (Fin n → β),
              ∏ l : Fin M₁,
                ((μWn (C l)).toReal *
                  (if strongTypical μ n δ (fun t ↦ (x t, C l t)) then (0 : ℝ) else 1)) :=
            Fintype.prod_sum _
        _ = ∑ C : Fin M₁ → (Fin n → β),
              (P_C C).toReal *
                (if ∀ l : Fin M₁, ¬ strongTypical μ n δ (fun t ↦ (x t, C l t)) then (1 : ℝ)
                 else 0) := by
            refine Finset.sum_congr rfl fun C _ ↦ ?_
            rw [Finset.prod_mul_distrib, show (P_C C).toReal = ∏ l : Fin M₁, (μWn (C l)).toReal by
              simp [P_C, PMF.pi_apply, ENNReal.toReal_prod]]
            congr 1
            by_cases hall : ∀ l : Fin M₁, ¬ strongTypical μ n δ (fun t ↦ (x t, C l t))
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
              exact Finset.prod_eq_one fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hall l)
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
              push Not at hall
              obtain ⟨l, hl⟩ := hall
              exact Finset.prod_eq_zero (Finset.mem_univ l)
                (ite_eq_left_iff.mpr fun h ↦ absurd hl h)
    rw [hprod, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ ↦ by split_ifs <;> ring
  have hpt_x : ∀ x : Fin n → α,
      (μXn x).toReal * (1 - q_cov x) ^ M₁ ≤
        2 * ((μXn x).toReal - p_typ x) +
          (μXn x).toReal * Real.exp (-((M₁ : ℝ) / 2) * v) := fun x ↦ by
    have hq_le_one : q_cov x ≤ 1 := by
      rw [← μWn.sum_toReal_eq_one]
      exact Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    have hp_le_x : p_typ x ≤ (μXn x).toReal := by
      rw [← sum_pi_prod_snd μ n x]
      exact Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    have h1q_nn : 0 ≤ 1 - q_cov x := sub_nonneg.mpr hq_le_one
    have h1q_le : 1 - q_cov x ≤ 1 := by
      have : 0 ≤ q_cov x :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      linarith
    by_cases hx0 : (μXn x).toReal = 0
    · rw [hx0, zero_mul, zero_mul, add_zero]
      have hp0 : p_typ x = 0 :=
        le_antisymm (hx0 ▸ hp_le_x)
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      linarith
    · have hx_pos : 0 < (μXn x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0)
      by_cases hhalf : p_typ x < (1 / 2) * (μXn x).toReal
      · have h1 : (μXn x).toReal * (1 - q_cov x) ^ M₁ ≤ (μXn x).toReal := by
          nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ h1q_nn h1q_le (n := M₁)) hx_pos.le]
        have h3 : 0 ≤ (μXn x).toReal * Real.exp (-((M₁ : ℝ) / 2) * v) :=
          mul_nonneg hx_pos.le (Real.exp_pos _).le
        linarith
      · push Not at hhalf
        have hq_lower : v / 2 ≤ q_cov x := by
          refine le_of_mul_le_mul_right ?_ hx_pos
          calc (v / 2) * (μXn x).toReal
              = v * ((1 / 2) * (μXn x).toReal) := by ring
            _ ≤ v * p_typ x := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
            _ ≤ q_cov x * (μXn x).toReal := hq_ge x
        have hbase : 1 - q_cov x ≤ Real.exp (-(v / 2)) := by
          linarith [Real.add_one_le_exp (-(v / 2))]
        have hpow : (1 - q_cov x) ^ M₁ ≤ Real.exp (-((M₁ : ℝ) / 2) * v) := by
          calc (1 - q_cov x) ^ M₁
              ≤ (Real.exp (-(v / 2))) ^ M₁ := pow_le_pow_left₀ h1q_nn hbase M₁
            _ = Real.exp (-((M₁ : ℝ) / 2) * v) := by rw [← Real.exp_nat_mul]; congr 1; ring
        nlinarith [mul_le_mul_of_nonneg_left hpow hx_pos.le]
  have hlln_sum : ∑ x : Fin n → α, ((μXn x).toReal - p_typ x) ≤ C_α / ((n : ℝ) * δ ^ 2) := by
    have heq : (∑ x : Fin n → α, ((μXn x).toReal - p_typ x)) =
        ∑ a : Fin n → α × β, if strongTypical μ n δ a then 0 else (μn a).toReal := by
      have hsub : ∀ x : Fin n → α,
          (μXn x).toReal - p_typ x =
            ∑ w : Fin n → β,
              if strongTypical μ n δ (fun t ↦ (x t, w t)) then 0
              else (μn (fun t ↦ (x t, w t))).toReal := fun x ↦ by
        rw [← sum_pi_prod_snd μ n x, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
      simp_rw [hsub]
      let eqv : ((Fin n → α) × (Fin n → β)) ≃ (Fin n → α × β) :=
        { toFun := fun p t ↦ (p.1 t, p.2 t)
          invFun := fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
    rw [heq]
    exact strongTypical_lln μ hn hδ
  rw [hswap]
  calc ∑ x : Fin n → α, (μXn x).toReal * (1 - q_cov x) ^ M₁
      ≤ ∑ x : Fin n → α, (2 * ((μXn x).toReal - p_typ x) +
          (μXn x).toReal * Real.exp (-((M₁ : ℝ) / 2) * v)) :=
        Finset.sum_le_sum fun x _ ↦ hpt_x x
    _ = 2 * (∑ x : Fin n → α, ((μXn x).toReal - p_typ x)) +
          (∑ x : Fin n → α, (μXn x).toReal) * Real.exp (-((M₁ : ℝ) / 2) * v) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 2 * (C_α / ((n : ℝ) * δ ^ 2)) + 1 * Real.exp (-((M₁ : ℝ) / 2) * v) := by
        rw [μXn.sum_toReal_eq_one]
        exact add_le_add (mul_le_mul_of_nonneg_left hlln_sum (by norm_num)) le_rfl
    _ = 2 * C_α / ((n : ℝ) * δ ^ 2) + Real.exp (-((M₁ : ℝ) / 2) * v) := by ring

private lemma packing_prob_bound
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ν : PMF (α × β)) {n : ℕ} (hn : 1 ≤ n) {δ' : ℝ} (s : Fin n → α)
    [DecidablePred (strongTypical ν n δ')] :
    let νS : PMF α := ν.map Prod.fst
    let νW : PMF β := ν.map Prod.snd
    let νWn : PMF (Fin n → β) := PMF.pi fun _ : Fin n ↦ νW
    let C_ν : ℝ := (Fintype.card (α × β) : ℝ)
    let c₂ : ℝ := logBound ν + C_ν * (logBound νS + logBound νW)
    let I_nat : ℝ := pmfShannonEntropyReal νW + pmfShannonEntropyReal νS - pmfShannonEntropyReal ν
    (∑ w : Fin n → β,
        if strongTypical ν n δ' (fun t ↦ (s t, w t)) then (νWn w).toReal else 0) ≤
      Real.exp (-(n : ℝ) * (I_nat - c₂ * δ')) := by
  classical
  intro νS νW νWn C_ν c₂ I_nat
  let νn : PMF (Fin n → α × β) := PMF.pi fun _ : Fin n ↦ ν
  let νSn : PMF (Fin n → α) := PMF.pi fun _ : Fin n ↦ νS
  by_cases hs0 : (νSn s).toReal = 0
  · have hzero : ∀ w : Fin n → β, ¬ strongTypical ν n δ' (fun t ↦ (s t, w t)) := fun w hsw ↦
      (strongTypical_pi_pos_toReal (strongTypical_map hsw Prod.fst)).ne' hs0
    simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
    exact (Real.exp_pos _).le
  · have hs_pos : 0 < (νSn s).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hs0)
    have hpt : ∀ w : Fin n → β,
        (if strongTypical ν n δ' (fun t ↦ (s t, w t)) then (νWn w).toReal else 0) *
            (νSn s).toReal ≤
          Real.exp (-(n : ℝ) * (I_nat - c₂ * δ')) * (νn (fun t ↦ (s t, w t))).toReal := fun w ↦ by
      split_ifs with hsw
      · have hlow := strongTypical_pi_lower hn hsw
        have hupS := strongTypical_pi_upper hn (strongTypical_map hsw Prod.fst)
        have hupW := strongTypical_pi_upper hn (strongTypical_map hsw Prod.snd)
        have hexp_eq :
            Real.exp (-(n : ℝ) * (pmfShannonEntropyReal νW - (C_ν * δ') * logBound νW)) *
              Real.exp (-(n : ℝ) * (pmfShannonEntropyReal νS - (C_ν * δ') * logBound νS)) =
            Real.exp (-(n : ℝ) * (I_nat - c₂ * δ')) *
              Real.exp (-(n : ℝ) * (pmfShannonEntropyReal ν + δ' * logBound ν)) := by
          simp only [I_nat, c₂, ← Real.exp_add]
          congr 1; ring
        calc (νWn w).toReal * (νSn s).toReal
            ≤ Real.exp (-(n : ℝ) * (pmfShannonEntropyReal νW - (C_ν * δ') * logBound νW)) *
                Real.exp (-(n : ℝ) * (pmfShannonEntropyReal νS - (C_ν * δ') * logBound νS)) :=
              mul_le_mul hupW hupS ENNReal.toReal_nonneg (Real.exp_pos _).le
          _ = Real.exp (-(n : ℝ) * (I_nat - c₂ * δ')) *
                Real.exp (-(n : ℝ) * (pmfShannonEntropyReal ν + δ' * logBound ν)) := hexp_eq
          _ ≤ Real.exp (-(n : ℝ) * (I_nat - c₂ * δ')) * (νn (fun t ↦ (s t, w t))).toReal :=
              mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
      · rw [zero_mul]
        exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    refine le_of_mul_le_mul_right ?_ hs_pos
    calc (∑ w : Fin n → β,
            if strongTypical ν n δ' (fun t ↦ (s t, w t)) then (νWn w).toReal else 0) *
            (νSn s).toReal
        = ∑ w : Fin n → β,
            (if strongTypical ν n δ' (fun t ↦ (s t, w t)) then (νWn w).toReal else 0) *
              (νSn s).toReal := Finset.sum_mul ..
      _ ≤ ∑ w : Fin n → β,
            Real.exp (-(n : ℝ) * (I_nat - c₂ * δ')) * (νn (fun t ↦ (s t, w t))).toReal :=
          Finset.sum_le_sum fun w _ ↦ hpt w
      _ = Real.exp (-(n : ℝ) * (I_nat - c₂ * δ')) *
            ∑ w : Fin n → β, (νn (fun t ↦ (s t, w t))).toReal := (Finset.mul_sum ..).symm
      _ = Real.exp (-(n : ℝ) * (I_nat - c₂ * δ')) * (νSn s).toReal := by
          rw [sum_pi_prod_snd ν n s]

private def misDecodeSingle {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (x₀ : X) (i : K) (w : Finset X) (s : S i) : Z i := by
  classical
  exact if h : ∃ x' ∈ w, B.pmf x' ≠ 0 ∧ B.sideInfo i x' = s then B.demand i h.choose
  else B.demand i x₀

private lemma misDecodeSingle_eq_of_support {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {P_XW : PMF (X × Finset X)} (hP : B.IsValidMISChannel P_XW)
    (x₀ : X) (i : K) {x : X} {w : Finset X} (hsupp : P_XW (x, w) ≠ 0) :
    misDecodeSingle B x₀ i w (B.sideInfo i x) = B.demand i x := by
  classical
  obtain ⟨hP_fst, hP_supp⟩ := (B.isValidMISChannel_iff P_XW).mp hP
  have hpx : B.pmf x ≠ 0 := by
    rw [← hP_fst, PMF.map_apply]
    intro h0
    exact hsupp (by simpa using tsum_eq_zero_iff.mp h0 (x, w))
  obtain ⟨hwMIS, hxw⟩ := hP_supp x w hsupp
  have hInd : B.broadcastGraph.IsIndepSet (w : Set X) :=
    ((mem_maxIndepSetFinset_iff B.broadcastGraph).mp hwMIS).1
  dsimp only [misDecodeSingle]
  split_ifs with h
  · obtain ⟨hx'w, hpx', hs'⟩ := h.choose_spec
    exact B.demand_eq_of_isIndepSet_broadcastGraph hInd i hx'w hxw hpx' hpx hs'
  · exact absurd ⟨x, hxw, hpx, rfl⟩ h

private lemma entropy_nat_mutualInfo_eq {Ω α β : Type*} [Fintype α] [Fintype β]
    {q : ℕ} (hq : 2 ≤ q) (p : PMF Ω) (U : Ω → α) (V : Ω → β) :
    pmfShannonEntropyReal (p.map U) + pmfShannonEntropyReal (p.map V) -
        pmfShannonEntropyReal (p.map fun ω ↦ (U ω, V ω)) =
      Real.log (q : ℝ) * mutualInfoBase q p U V := by
  have hlog : Real.log (q : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
  rw [mutualInfoBase_eq_add_sub_joint, entropyBase_eq_pmfShannonEntropyReal_div,
    entropyBase_eq_pmfShannonEntropyReal_div, entropyBase_eq_pmfShannonEntropyReal_div]
  field_simp [hlog]

end CoveringAndPacking

/-! ### 4. Compress-and-bin random coding and operational achievability (Theorem 1) -/

section MainAchievability

/-- **Operational achievability coding theorem for Theorem 1**:
For any finite-alphabet $K$-user computation broadcast model `B` and any valid MIS test channel
`P_XW : PMF (X × Finset X)` satisfying `B.IsValidMISChannel P_XW`, every base-`B.base` rate `R`
strictly exceeding $\max_{i \in K} I_q(X; W \mid \mathcal{S}_i)$ is operationally achievable
(`B.IsAchievableRate R`). -/
theorem BroadcastModel.isAchievableRate_of_isValidMISChannel
    {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {P_XW : PMF (X × Finset X)} (hP : B.IsValidMISChannel P_XW) {R : ℝ}
    (hR : ∀ i : K,
      condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1) < R) :
    B.IsAchievableRate R := by
  classical
  intro ε hε
  obtain ⟨hP_fst, _⟩ := (B.isValidMISChannel_iff P_XW).mp hP
  obtain ⟨x₀, _⟩ := B.pmf.support_nonempty
  have hbase : 2 ≤ B.base := B.two_le_base
  have hq_gt_one : (1 : ℝ) < (B.base : ℝ) := by exact_mod_cast (by omega : 1 < B.base)
  have hq_pos : (0 : ℝ) < (B.base : ℝ) := by linarith
  have hlogq : 0 < Real.log (B.base : ℝ) := Real.log_pos hq_gt_one
  let P_W : PMF (Finset X) := P_XW.map Prod.snd
  let P_SW : ∀ i : K, PMF (S i × Finset X) := fun i ↦
    P_XW.map fun xw ↦ (B.sideInfo i xw.1, xw.2)
  let P_S : ∀ i : K, PMF (S i) := fun i ↦ (P_SW i).map Prod.fst
  have hPSW_snd : ∀ i : K, (P_SW i).map Prod.snd = P_W := fun i ↦ by
    dsimp only [P_SW, P_W]; rw [PMF.map_comp]; rfl
  let I_XW : ℝ := mutualInfoBase B.base P_XW Prod.fst Prod.snd
  let I_WS : K → ℝ := fun i ↦ mutualInfoBase B.base P_XW Prod.snd (fun xw ↦ B.sideInfo i xw.1)
  let I_cond : K → ℝ := fun i ↦
    condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1)
  have hI_cond_eq : ∀ i : K, I_cond i = I_XW - I_WS i := fun i ↦
    condMutualInfoBase_eq_sub_mutualInfoBase_of_comp B.base P_XW Prod.fst Prod.snd (B.sideInfo i)
  let r_max : ℝ := Finset.univ.sup' Finset.univ_nonempty I_cond
  have hr_max_lt : r_max < R := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hR i
  have hr_max_nn : 0 ≤ r_max := by
    obtain ⟨i₀⟩ := ‹Nonempty K›
    exact le_trans (condMutualInfoBase_nonneg B.base P_XW Prod.fst Prod.snd _)
      (Finset.le_sup' I_cond (Finset.mem_univ i₀))
  have hR_pos : 0 < R := lt_of_le_of_lt hr_max_nn hr_max_lt
  let η : ℝ := (R - r_max) / 4
  have hη : 0 < η := by dsimp only [η]; linarith
  let R' : ℝ := I_XW + 2 * η
  have hIXW_nn : 0 ≤ I_XW := mutualInfoBase_nonneg B.base P_XW Prod.fst Prod.snd
  have hR'_pos : 0 < R' := by dsimp only [R']; linarith
  have hR'_sub : ∀ i : K, R' - R ≤ I_WS i - 2 * η := fun i ↦ by
    have hle : I_cond i ≤ r_max := Finset.le_sup' I_cond (Finset.mem_univ i)
    rw [hI_cond_eq i] at hle
    dsimp only [R', η]; linarith
  let C_α : ℝ := (Fintype.card (X × Finset X) : ℝ)
  let c₁ : ℝ := logBound P_XW + C_α * (logBound B.pmf + logBound P_W)
  let c₂ : K → ℝ := fun i ↦
    logBound (P_SW i) +
      (Fintype.card (S i × Finset X) : ℝ) * (logBound (P_S i) + logBound P_W)
  have hc₁_nn : 0 ≤ c₁ := add_nonneg (logBound_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (logBound_nonneg _) (logBound_nonneg _)))
  have hc₂_nn : ∀ i : K, 0 ≤ c₂ i * C_α := fun i ↦
    mul_nonneg (add_nonneg (logBound_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (logBound_nonneg _) (logBound_nonneg _))))
      (Nat.cast_nonneg _)
  let c₂_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : K ↦ c₂ i * C_α
  have hc₂_max_nn : 0 ≤ c₂_max := by
    obtain ⟨i₀⟩ := ‹Nonempty K›
    exact le_trans (hc₂_nn i₀) (Finset.le_sup' (fun i : K ↦ c₂ i * C_α) (Finset.mem_univ i₀))
  let c_tot : ℝ := c₁ + c₂_max + 1
  have hc_tot_pos : 0 < c_tot := by dsimp only [c_tot]; linarith
  let δ : ℝ := (η * Real.log (B.base : ℝ)) / c_tot
  have hδ : 0 < δ := div_pos (mul_pos hη hlogq) hc_tot_pos
  have hc₁δ : c₁ * δ ≤ η * Real.log (B.base : ℝ) := by
    have h1 : c₁ / c_tot ≤ 1 := (div_le_one hc_tot_pos).mpr (by dsimp only [c_tot]; linarith)
    calc c₁ * δ = (c₁ / c_tot) * (η * Real.log (B.base : ℝ)) := by dsimp only [δ]; ring
      _ ≤ 1 * (η * Real.log (B.base : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hη hlogq).le
      _ = η * Real.log (B.base : ℝ) := one_mul _
  have hc₂δ : ∀ i : K, c₂ i * (C_α * δ) ≤ η * Real.log (B.base : ℝ) := fun i ↦ by
    have hle : c₂ i * C_α ≤ c₂_max :=
      Finset.le_sup' (fun j : K ↦ c₂ j * C_α) (Finset.mem_univ i)
    have h1 : (c₂ i * C_α) / c_tot ≤ 1 :=
      (div_le_one hc_tot_pos).mpr (by dsimp only [c_tot]; linarith)
    calc c₂ i * (C_α * δ)
        = ((c₂ i * C_α) / c_tot) * (η * Real.log (B.base : ℝ)) := by dsimp only [δ]; ring
      _ ≤ 1 * (η * Real.log (B.base : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hη hlogq).le
      _ = η * Real.log (B.base : ℝ) := one_mul _
  have hI_XW_nat : pmfShannonEntropyReal B.pmf + pmfShannonEntropyReal P_W -
      pmfShannonEntropyReal P_XW = Real.log (B.base : ℝ) * I_XW := by
    have h1 := entropy_nat_mutualInfo_eq B.two_le_base P_XW Prod.fst Prod.snd
    simpa only [hP_fst, P_W, show (fun xw : X × Finset X ↦ (xw.1, xw.2)) = id from rfl,
      PMF.map_id] using h1
  have hI_WS_nat : ∀ i : K, pmfShannonEntropyReal P_W + pmfShannonEntropyReal (P_S i) -
      pmfShannonEntropyReal (P_SW i) = Real.log (B.base : ℝ) * I_WS i := fun i ↦ by
    have h1 := entropy_nat_mutualInfo_eq B.two_le_base P_XW Prod.snd (fun xw ↦ B.sideInfo i xw.1)
    have hPS_eq : P_S i = P_XW.map (fun xw ↦ B.sideInfo i xw.1) := by
      dsimp only [P_S, P_SW]; rw [PMF.map_comp]; rfl
    have hPSW_ent : pmfShannonEntropyReal (P_SW i) =
        pmfShannonEntropyReal (P_XW.map fun xw ↦ (xw.2, B.sideInfo i xw.1)) := by
      have hmap : P_XW.map (fun xw ↦ (xw.2, B.sideInfo i xw.1)) = (P_SW i).map Prod.swap := by
        dsimp only [P_SW]; rw [PMF.map_comp]; rfl
      rw [hmap, pmfShannonEntropyReal_map_of_injective (P_SW i) Prod.swap_injective]
    rw [hPS_eq, hPSW_ent]
    exact h1
  let k : ℝ := (Fintype.card K : ℝ)
  have hk_pos : 0 < k := by dsimp only [k]; exact_mod_cast Fintype.card_pos (α := K)
  let N₁ : ℕ := Nat.ceil (2 / (R * Real.log (B.base : ℝ)))
  let N₂ : ℕ := Nat.ceil (6 * k * C_α / (ε * δ ^ 2)) + 1
  let N₃ : ℕ := Nat.ceil (12 * k / (ε * η * Real.log (B.base : ℝ))) + 1
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₂ : N₂ ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hnN₃ : N₃ ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let M₀ : ℕ := Nat.floor ((B.base : ℝ) ^ ((n : ℝ) * R))
  let M₁ : ℕ := Nat.ceil ((B.base : ℝ) ^ ((n : ℝ) * R'))
  have hpowR_ge_two : (2 : ℝ) ≤ (B.base : ℝ) ^ ((n : ℝ) * R) := by
    have harg : (2 : ℝ) ≤ (n : ℝ) * (R * Real.log (B.base : ℝ)) :=
      (div_le_iff₀ (mul_pos hR_pos hlogq)).mp
        (le_trans (Nat.le_ceil _) (by exact_mod_cast hnN₁))
    rw [Real.rpow_def_of_pos hq_pos]
    exact le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)])
      (Real.exp_le_exp.mpr (by linarith))
  have hM₀_ge_two : 2 ≤ M₀ := Nat.le_floor hpowR_ge_two
  have hM₀_pos : 0 < M₀ := by omega
  have hM₀_pos_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hM₀_le : (M₀ : ℝ) ≤ (B.base : ℝ) ^ ((n : ℝ) * R) :=
    Nat.floor_le (Real.rpow_nonneg hq_pos.le _)
  have hM₀_lower : (1 / 2) * (B.base : ℝ) ^ ((n : ℝ) * R) ≤ (M₀ : ℝ) := by
    linarith [Nat.sub_one_lt_floor ((B.base : ℝ) ^ ((n : ℝ) * R))]
  have hrate : Real.log (M₀ : ℝ) / Real.log (B.base : ℝ) ≤ (n : ℝ) * R := by
    rw [div_le_iff₀ hlogq]
    calc Real.log (M₀ : ℝ)
        ≤ Real.log ((B.base : ℝ) ^ ((n : ℝ) * R)) := Real.log_le_log hM₀_pos_r hM₀_le
      _ = (n : ℝ) * R * Real.log (B.base : ℝ) := Real.log_rpow hq_pos _
  have hpowR'_ge_one : (1 : ℝ) ≤ (B.base : ℝ) ^ ((n : ℝ) * R') :=
    Real.one_le_rpow hq_gt_one.le (mul_nonneg hn_pos.le hR'_pos.le)
  have hM₁_pos : 0 < M₁ := Nat.ceil_pos.mpr (by linarith)
  have hM₁_ge : (B.base : ℝ) ^ ((n : ℝ) * R') ≤ (M₁ : ℝ) := Nat.le_ceil _
  have hM₁_le : (M₁ : ℝ) ≤ 2 * (B.base : ℝ) ^ ((n : ℝ) * R') := by
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hq_pos.le ((n : ℝ) * R'))]
  let δ' : ℝ := C_α * δ
  let P_Xn : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ B.pmf
  let P_Wn : PMF (Fin n → Finset X) := PMF.pi fun _ : Fin n ↦ P_W
  let P_C : PMF (Fin M₁ → (Fin n → Finset X)) := PMF.pi fun _ : Fin M₁ ↦ P_Wn
  have : Nonempty (Fin M₀) := ⟨⟨0, hM₀_pos⟩⟩
  let P_B : PMF (Fin M₁ → Fin M₀) := PMF.pi fun _ : Fin M₁ ↦ PMF.uniformFintype (Fin M₀)
  let encIdx : (Fin M₁ → (Fin n → Finset X)) → (Fin n → X) → Fin M₁ := fun C x ↦
    if h : ∃ l : Fin M₁, strongTypical P_XW n δ (fun t ↦ (x t, C l t)) then h.choose
    else ⟨0, hM₁_pos⟩
  let mkCode : (Fin M₁ → (Fin n → Finset X)) → (Fin M₁ → Fin M₀) → BroadcastCode B n M₀ :=
    fun C b ↦
      { enc := fun x ↦ b (encIdx C x)
        dec := fun i m s ↦
          if h : ∃ l : Fin M₁,
              b l = m ∧ strongTypical (P_SW i) n δ' (fun t ↦ (s t, C l t)) then
            fun t ↦ misDecodeSingle B x₀ i (C h.choose t) (s t)
          else
            fun _ ↦ B.demand i x₀ }
  let errInd : (Fin M₁ → (Fin n → Finset X)) → (Fin M₁ → Fin M₀) → K → (Fin n → X) → ℝ :=
    fun C b i x ↦
      if (mkCode C b).dec i ((mkCode C b).enc x) ((B.blockModel n).sideInfo i x) ≠
          (B.blockModel n).demand i x then (P_Xn x).toReal else 0
  let covInd : (Fin M₁ → (Fin n → Finset X)) → (Fin n → X) → ℝ := fun C x ↦
    if ∀ l : Fin M₁, ¬ strongTypical P_XW n δ (fun t ↦ (x t, C l t)) then (P_Xn x).toReal else 0
  let typSW : K → (Fin n → X) → (Fin n → Finset X) → Prop := fun i x w ↦
    strongTypical (P_SW i) n δ' (fun t ↦ (B.sideInfo i (x t), w t))
  have herr_pt : ∀ C b i x,
      errInd C b i x ≤ covInd C x +
        ∑ l : Fin M₁, if l ≠ encIdx C x ∧ b l = b (encIdx C x) ∧ typSW i x (C l) then
          (P_Xn x).toReal else 0 := fun C b i x ↦ by
    have hsum_nn : 0 ≤ ∑ l : Fin M₁,
        if l ≠ encIdx C x ∧ b l = b (encIdx C x) ∧ typSW i x (C l) then (P_Xn x).toReal else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    by_cases hcov : ∃ l : Fin M₁, strongTypical P_XW n δ (fun t ↦ (x t, C l t))
    · have hnotall : ¬ (∀ l : Fin M₁, ¬ strongTypical P_XW n δ (fun t ↦ (x t, C l t))) := by
        push Not; exact hcov
      have hcov0 : covInd C x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnotall
      rw [hcov0, zero_add]
      have hlstar_typ : strongTypical P_XW n δ (fun t ↦ (x t, C (encIdx C x) t)) := by
        have hidx : encIdx C x = hcov.choose := by dsimp only [encIdx]; split_ifs; rfl
        rw [hidx]
        exact hcov.choose_spec
      have hlstar_sw : typSW i x (C (encIdx C x)) :=
        strongTypical_map hlstar_typ (fun xw ↦ (B.sideInfo i xw.1, xw.2))
      by_cases hcoll : ∃ l : Fin M₁, l ≠ encIdx C x ∧ b l = b (encIdx C x) ∧ typSW i x (C l)
      · obtain ⟨l, hl⟩ := hcoll
        have hle1 : errInd C b i x ≤ (P_Xn x).toReal := by
          dsimp only [errInd]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        have hle2 : (P_Xn x).toReal ≤ ∑ l' : Fin M₁,
            if l' ≠ encIdx C x ∧ b l' = b (encIdx C x) ∧ typSW i x (C l') then
              (P_Xn x).toReal else 0 :=
          (ite_eq_left_iff.mpr fun h ↦ absurd hl h).symm.trans_le
            (Finset.single_le_sum
              (f := fun l' : Fin M₁ ↦
                if l' ≠ encIdx C x ∧ b l' = b (encIdx C x) ∧ typSW i x (C l') then
                  (P_Xn x).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              (Finset.mem_univ l))
        exact le_trans hle1 hle2
      · push Not at hcoll
        have hdec_eq : (mkCode C b).dec i ((mkCode C b).enc x) ((B.blockModel n).sideInfo i x) =
            (B.blockModel n).demand i x := by
          change (if h : ∃ l : Fin M₁,
              b l = b (encIdx C x) ∧
                strongTypical (P_SW i) n δ'
                  (fun t ↦ ((B.blockModel n).sideInfo i x t, C l t)) then
            fun t ↦ misDecodeSingle B x₀ i (C h.choose t) ((B.blockModel n).sideInfo i x t)
          else fun _ ↦ B.demand i x₀) = (B.blockModel n).demand i x
          split_ifs with hex
          · have hch_eq : hex.choose = encIdx C x := by
              by_contra hne
              obtain ⟨hb_eq, htyp_ch⟩ := hex.choose_spec
              exact hcoll hex.choose hne hb_eq
                (by simpa only [BroadcastModel.blockModel_sideInfo] using htyp_ch)
            rw [hch_eq]
            ext t
            rw [BroadcastModel.blockModel_sideInfo, BroadcastModel.blockModel_demand]
            exact misDecodeSingle_eq_of_support B hP x₀ i (strongTypical_ne_zero hlstar_typ t)
          · exact absurd
              ⟨encIdx C x, rfl, by simpa only [BroadcastModel.blockModel_sideInfo] using hlstar_sw⟩
              hex
        simpa only [errInd, hdec_eq, ne_eq, not_true_eq_false, ↓reduceIte] using hsum_nn
    · push Not at hcov
      have hcov1 : covInd C x = (P_Xn x).toReal := ite_eq_left_iff.mpr fun h ↦ absurd hcov h
      have hle1 : errInd C b i x ≤ (P_Xn x).toReal := by
        dsimp only [errInd]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      linarith
  have havg_b : ∀ C i x,
      (∑ b : Fin M₁ → Fin M₀, (P_B b).toReal * errInd C b i x) ≤
        covInd C x + (1 / (M₀ : ℝ)) * ∑ l : Fin M₁, if typSW i x (C l) then (P_Xn x).toReal
          else 0 := fun C i x ↦ by
    have hstep1 :
        (∑ b : Fin M₁ → Fin M₀, (P_B b).toReal * errInd C b i x) ≤
          covInd C x + ∑ l : Fin M₁, ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal *
            (if l ≠ encIdx C x ∧ b l = b (encIdx C x) ∧ typSW i x (C l) then
              (P_Xn x).toReal else 0) := by
      calc _ ≤ ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal * (covInd C x +
                ∑ l : Fin M₁, if l ≠ encIdx C x ∧ b l = b (encIdx C x) ∧ typSW i x (C l) then
                  (P_Xn x).toReal else 0) :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (herr_pt C b i x)
              ENNReal.toReal_nonneg
        _ = (∑ b : Fin M₁ → Fin M₀, (P_B b).toReal) * covInd C x +
              ∑ l : Fin M₁, ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal *
                (if l ≠ encIdx C x ∧ b l = b (encIdx C x) ∧ typSW i x (C l) then
                  (P_Xn x).toReal else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
        _ = _ := by rw [P_B.sum_toReal_eq_one, one_mul]
    refine le_trans hstep1 (add_le_add le_rfl ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hne : l ≠ encIdx C x
    · by_cases htyp : typSW i x (C l)
      · have heq : ∀ b : Fin M₁ → Fin M₀,
            (P_B b).toReal *
              (if l ≠ encIdx C x ∧ b l = b (encIdx C x) ∧ typSW i x (C l) then
                (P_Xn x).toReal else 0) =
              ((P_B b).toReal * (if b l = b (encIdx C x) then (1 : ℝ) else 0)) *
                (P_Xn x).toReal := fun b ↦ by
          by_cases hb : b l = b (encIdx C x)
          · simp [hne, hb, htyp]
          · simp [hb]
        simp_rw [heq, ← Finset.sum_mul]
        dsimp only [P_B]
        rw [sum_pi_pair_eq_uniform hne]
        simp [htyp]
      · simp [htyp]
    · simp only [hne, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (by positivity)
        (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  have hcov_bound :
      (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal * ∑ x : Fin n → X, covInd C x) ≤
        2 * C_α / ((n : ℝ) * δ ^ 2) +
          Real.exp (-((M₁ : ℝ) / 2) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ))) := by
    have hcov := covering_expectation_bound P_XW (M₁ := M₁) hn1 hδ
    simpa only [hP_fst, P_W, P_Xn, P_Wn, P_C, C_α, c₁, hI_XW_nat, covInd] using hcov
  have hpack_bound : ∀ i : K,
      (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
          ∑ x : Fin n → X, (1 / (M₀ : ℝ)) * ∑ l : Fin M₁,
            if typSW i x (C l) then (P_Xn x).toReal else 0) ≤
        ((M₁ : ℝ) / (M₀ : ℝ)) *
          Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) := fun i ↦ by
    have hrew :
        (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
            ∑ x : Fin n → X, (1 / (M₀ : ℝ)) * ∑ l : Fin M₁,
              if typSW i x (C l) then (P_Xn x).toReal else 0) =
          (1 / (M₀ : ℝ)) * ∑ x : Fin n → X, (P_Xn x).toReal *
            ∑ l : Fin M₁, ∑ C : Fin M₁ → (Fin n → Finset X),
              (P_C C).toReal * (if typSW i x (C l) then (1 : ℝ) else 0) := by
      have h1 : ∀ C : Fin M₁ → (Fin n → Finset X),
          (P_C C).toReal * ∑ x : Fin n → X, (1 / (M₀ : ℝ)) * ∑ l : Fin M₁,
              (if typSW i x (C l) then (P_Xn x).toReal else 0) =
            (1 / (M₀ : ℝ)) * ∑ x : Fin n → X, (P_Xn x).toReal * ∑ l : Fin M₁,
              (P_C C).toReal * (if typSW i x (C l) then (1 : ℝ) else 0) := fun C ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hrew]
    have hcoord : ∀ (x : Fin n → X) (l : Fin M₁),
        (∑ C : Fin M₁ → (Fin n → Finset X),
            (P_C C).toReal * (if typSW i x (C l) then (1 : ℝ) else 0)) ≤
          Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) := fun x l ↦ by
      rw [sum_pi_eval_mul_local P_Wn (fun w ↦ if typSW i x w then (1 : ℝ) else 0) l]
      have heq : (∑ w : Fin n → Finset X, (P_Wn w).toReal * (if typSW i x w then (1 : ℝ) else 0)) =
          ∑ w : Fin n → Finset X, if typSW i x w then (P_Wn w).toReal else 0 :=
        Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
      rw [heq]
      have hpk := packing_prob_bound (P_SW i) hn1 (δ' := δ') (fun t ↦ B.sideInfo i (x t))
      simpa only [hPSW_snd i, P_S, P_Wn, c₂, hI_WS_nat i, typSW] using hpk
    calc (1 / (M₀ : ℝ)) * ∑ x : Fin n → X, (P_Xn x).toReal * ∑ l : Fin M₁, _
        ≤ (1 / (M₀ : ℝ)) * ∑ x : Fin n → X, (P_Xn x).toReal *
            ∑ _l : Fin M₁, Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hcoord x l)
              ENNReal.toReal_nonneg) (by positivity)
      _ = ((M₁ : ℝ) / (M₀ : ℝ)) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul, P_Xn.sum_toReal_eq_one, one_mul]
          ring
  have hy_pos : 0 < (n : ℝ) * (η * Real.log (B.base : ℝ)) :=
    mul_pos hn_pos (mul_pos hη hlogq)
  have hgt_N₃ : 12 * k / (ε * η * Real.log (B.base : ℝ)) < (n : ℝ) := by
    have h1 := Nat.le_ceil (12 * k / (ε * η * Real.log (B.base : ℝ)))
    have h2 : (Nat.ceil (12 * k / (ε * η * Real.log (B.base : ℝ))) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hnN₃
    linarith
  have hmul_N₃ := (div_lt_iff₀ (mul_pos (mul_pos hε hη) hlogq)).mp hgt_N₃
  have hterm1_lt : k * (2 * C_α / ((n : ℝ) * δ ^ 2)) < ε / 3 := by
    have hgt : 6 * k * C_α / (ε * δ ^ 2) < (n : ℝ) := by
      have h1 := Nat.le_ceil (6 * k * C_α / (ε * δ ^ 2))
      have h2 : (Nat.ceil (6 * k * C_α / (ε * δ ^ 2)) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hnN₂
      linarith
    have hmul := (div_lt_iff₀ (mul_pos hε (sq_pos_of_pos hδ))).mp hgt
    rw [mul_div_assoc', div_lt_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]
    linarith
  have hterm2_lt :
      k * Real.exp (-((M₁ : ℝ) / 2) *
          Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ))) < ε / 3 := by
    have hexp_ge :
        (n : ℝ) * (η * Real.log (B.base : ℝ)) / 2 ≤
          ((M₁ : ℝ) / 2) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ)) := by
      have h1 : Real.exp ((n : ℝ) * (η * Real.log (B.base : ℝ))) ≤
          (M₁ : ℝ) * Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ)) := by
        calc Real.exp ((n : ℝ) * (η * Real.log (B.base : ℝ)))
            ≤ Real.exp ((n : ℝ) * (R' * Real.log (B.base : ℝ) -
                (Real.log (B.base : ℝ) * I_XW + c₁ * δ))) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp only [R']; linarith)
                hn_pos.le)
          _ = (B.base : ℝ) ^ ((n : ℝ) * R') *
                Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ)) := by
              rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_add]; congr 1; ring
          _ ≤ (M₁ : ℝ) * Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ)) :=
              mul_le_mul_of_nonneg_right hM₁_ge (Real.exp_pos _).le
      linarith [Real.add_one_le_exp ((n : ℝ) * (η * Real.log (B.base : ℝ)))]
    have hbound :
        Real.exp (-((M₁ : ℝ) / 2) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ))) ≤
          2 / ((n : ℝ) * (η * Real.log (B.base : ℝ))) := by
      calc Real.exp (-((M₁ : ℝ) / 2) *
              Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ)))
          ≤ Real.exp (-((n : ℝ) * (η * Real.log (B.base : ℝ)) / 2)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / ((n : ℝ) * (η * Real.log (B.base : ℝ)) / 2) :=
            exp_neg_le_inv (half_pos hy_pos)
        _ = 2 / ((n : ℝ) * (η * Real.log (B.base : ℝ))) := by field_simp
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound hk_pos.le) ?_
    rw [mul_div_assoc', div_lt_iff₀ hy_pos]
    linarith
  have hterm3_lt :
      (∑ i : K, ((M₁ : ℝ) / (M₀ : ℝ)) *
          Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ'))) < ε / 3 := by
    have hratio_M : (M₁ : ℝ) / (M₀ : ℝ) ≤
        4 * Real.exp ((n : ℝ) * (R' - R) * Real.log (B.base : ℝ)) := by
      calc (M₁ : ℝ) / (M₀ : ℝ)
          ≤ (2 * (B.base : ℝ) ^ ((n : ℝ) * R')) / ((1 / 2) * (B.base : ℝ) ^ ((n : ℝ) * R)) :=
            div_le_div₀ (by positivity) hM₁_le
              (mul_pos (by norm_num) (Real.rpow_pos_of_pos hq_pos _)) hM₀_lower
        _ = 4 * Real.exp ((n : ℝ) * (R' - R) * Real.log (B.base : ℝ)) := by
            rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hq_pos,
              div_eq_iff (mul_ne_zero (by norm_num) (Real.exp_pos _).ne')]
            calc 2 * Real.exp (Real.log (B.base : ℝ) * ((n : ℝ) * R'))
                = 4 * (1 / 2) * Real.exp ((n : ℝ) * (R' - R) * Real.log (B.base : ℝ) +
                    Real.log (B.base : ℝ) * ((n : ℝ) * R)) := by
                  congr 1
                  · norm_num
                  · congr 1; ring
              _ = 4 * Real.exp ((n : ℝ) * (R' - R) * Real.log (B.base : ℝ)) *
                    (1 / 2 * Real.exp (Real.log (B.base : ℝ) * ((n : ℝ) * R))) := by
                  rw [Real.exp_add]; ring
    have huser : ∀ i : K,
        ((M₁ : ℝ) / (M₀ : ℝ)) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) ≤
          4 / ((n : ℝ) * (η * Real.log (B.base : ℝ))) := fun i ↦ by
      have hexp_le : (n : ℝ) * (R' - R) * Real.log (B.base : ℝ) +
          (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) ≤
          -((n : ℝ) * (η * Real.log (B.base : ℝ))) := by
        have h1 : (R' - R) * Real.log (B.base : ℝ) ≤ (I_WS i - 2 * η) * Real.log (B.base : ℝ) :=
          mul_le_mul_of_nonneg_right (hR'_sub i) hlogq.le
        have h2 : c₂ i * δ' ≤ η * Real.log (B.base : ℝ) := hc₂δ i
        nlinarith
      calc ((M₁ : ℝ) / (M₀ : ℝ)) *
              Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ'))
          ≤ 4 * Real.exp ((n : ℝ) * (R' - R) * Real.log (B.base : ℝ)) *
              Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) :=
            mul_le_mul_of_nonneg_right hratio_M (Real.exp_pos _).le
        _ = 4 * Real.exp ((n : ℝ) * (R' - R) * Real.log (B.base : ℝ) +
              (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ'))) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ 4 * Real.exp (-((n : ℝ) * (η * Real.log (B.base : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ ≤ 4 * (1 / ((n : ℝ) * (η * Real.log (B.base : ℝ)))) :=
            mul_le_mul_of_nonneg_left (exp_neg_le_inv hy_pos) (by norm_num)
        _ = 4 / ((n : ℝ) * (η * Real.log (B.base : ℝ))) := by ring
    calc ∑ i : K, ((M₁ : ℝ) / (M₀ : ℝ)) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ'))
        ≤ ∑ _i : K, (4 / ((n : ℝ) * (η * Real.log (B.base : ℝ)))) :=
          Finset.sum_le_sum fun i _ ↦ huser i
      _ = k * (4 / ((n : ℝ) * (η * Real.log (B.base : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul, k]
      _ < ε / 3 := by rw [mul_div_assoc', div_lt_iff₀ hy_pos]; linarith
  have hexp_total :
      (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
          ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal *
            ∑ i : K, (mkCode C b).errorProb i) < ε := by
    have hrew :
        (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
            ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal *
              ∑ i : K, (mkCode C b).errorProb i) =
          ∑ i : K, ∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
            ∑ x : Fin n → X, ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal * errInd C b i x := by
      have h1 : ∀ C : Fin M₁ → (Fin n → Finset X),
          (P_C C).toReal * ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal *
              ∑ i : K, (mkCode C b).errorProb i =
            ∑ i : K, (P_C C).toReal * ∑ x : Fin n → X, ∑ b : Fin M₁ → Fin M₀,
              (P_B b).toReal * errInd C b i x := fun C ↦ by
        simp_rw [BroadcastCode.errorProb_def, BroadcastModel.blockModel_pmf]
        have hswap_b : ∀ b : Fin M₁ → Fin M₀,
            (P_B b).toReal * ∑ i : K, ∑ x : Fin n → X, errInd C b i x =
              ∑ i : K, ∑ x : Fin n → X, (P_B b).toReal * errInd C b i x := fun b ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
        change (P_C C).toReal * ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal *
            ∑ i : K, ∑ x : Fin n → X, errInd C b i x = _
        simp_rw [hswap_b]
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg _ Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hrew]
    have hper_i : ∀ i : K,
        (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
            ∑ x : Fin n → X, ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal * errInd C b i x) ≤
          (2 * C_α / ((n : ℝ) * δ ^ 2) +
            Real.exp (-((M₁ : ℝ) / 2) *
              Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ)))) +
          ((M₁ : ℝ) / (M₀ : ℝ)) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) := fun i ↦ by
      calc _ ≤ ∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
                ∑ x : Fin n → X, (covInd C x +
                  (1 / (M₀ : ℝ)) * ∑ l : Fin M₁, if typSW i x (C l) then (P_Xn x).toReal
                    else 0) :=
            Finset.sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ ↦ havg_b C i x) ENNReal.toReal_nonneg
        _ = (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal * ∑ x : Fin n → X, covInd C x) +
            (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
              ∑ x : Fin n → X, (1 / (M₀ : ℝ)) * ∑ l : Fin M₁,
                if typSW i x (C l) then (P_Xn x).toReal else 0) := by
            simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        _ ≤ _ := add_le_add hcov_bound (hpack_bound i)
    calc ∑ i : K, _
        ≤ ∑ i : K, ((2 * C_α / ((n : ℝ) * δ ^ 2) +
            Real.exp (-((M₁ : ℝ) / 2) *
              Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ)))) +
          ((M₁ : ℝ) / (M₀ : ℝ)) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ'))) :=
          Finset.sum_le_sum fun i _ ↦ hper_i i
      _ = k * (2 * C_α / ((n : ℝ) * δ ^ 2)) +
          k * Real.exp (-((M₁ : ℝ) / 2) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_XW + c₁ * δ))) +
          ∑ i : K, ((M₁ : ℝ) / (M₀ : ℝ)) *
            Real.exp (-(n : ℝ) * (Real.log (B.base : ℝ) * I_WS i - c₂ i * δ')) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [k]; ring
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hterm1_lt hterm2_lt) hterm3_lt
      _ = ε := by ring
  have hexists : ∃ (C : Fin M₁ → (Fin n → Finset X)) (b : Fin M₁ → Fin M₀),
      ∑ i : K, (mkCode C b).errorProb i < ε := by
    by_contra hall
    push Not at hall
    have hge : ε ≤
        ∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
          ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal * ∑ i : K, (mkCode C b).errorProb i := by
      calc ε = (∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal) *
              ((∑ b : Fin M₁ → Fin M₀, (P_B b).toReal) * ε) := by
            rw [P_C.sum_toReal_eq_one, P_B.sum_toReal_eq_one, one_mul, one_mul]
        _ = ∑ C : Fin M₁ → (Fin n → Finset X), (P_C C).toReal *
              ∑ b : Fin M₁ → Fin M₀, (P_B b).toReal * ε := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun C _ ↦ by rw [Finset.sum_mul]
        _ ≤ _ :=
            Finset.sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hall C b)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    linarith
  obtain ⟨C, b, hCb⟩ := hexists
  refine ⟨M₀, mkCode C b, hM₀_pos, hrate, fun i ↦ ?_⟩
  exact lt_of_le_of_lt
    (Finset.single_le_sum (fun j _ ↦ (mkCode C b).errorProb_nonneg j) (Finset.mem_univ i)) hCb

end MainAchievability

end Papers.arxiv_2502_13688
