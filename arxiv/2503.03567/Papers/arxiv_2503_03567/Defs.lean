module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Mathieu, "Visual tests using
   several safe confidence intervals", arXiv:2503.03567, https://arxiv.org/abs/2503.03567.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Visual Overlap Tests Using Safe Confidence Intervals

This module defines the fundamental statistical constructions from Timothée Mathieu,
*Visual tests using several safe confidence intervals* (`arXiv:2503.03567`):

- **Symmetric betting e-variable process and confidence intervals**: `eVarProcess` ($E_n(z; X, W)$)
  built as $\frac{1}{2}\max(K_n^+(z), K_n^-(z))$ from the positive and negative predictable betting
  wealth processes (`ProbabilityTheory.bettingWealthProcess`), and its level-$(1 - \alpha)$
  sublevel confidence set `eConfInterval` ($C_n(\alpha; X, W)$).
- **Interval geometry and order relations**: lower and upper endpoints `ciLower`, `ciUpper`,
  interval length `ciLength` ($L(I)$), and visual overlap/separation relations `intervalGeConst`
  ($I \ge a$), `intervalGeAdd` ($I \ge J + a$), `intervalLt` ($I < J$), `intervalGt` ($I > J$),
  and `intervalOverlap` ($I \cap J \neq \emptyset$).
- **Fixed-time and sequential overlap tests**: three-hypothesis decision type `OverlapDecision`
  ($H_1^-, H_0, H_1^+$), the fixed-time overlap rule `fixedTimeOverlapTest`, the anytime sequential
  test `anytimeOverlapStep` / `anytimeOverlapDecision` (Algorithm 1), and the bilateral rejection
  predicate `bilateralReject`.
- **Empirical variance and calibrated weight sequences**: empirical mean `empMean` and variance
  `empVar` with Popoviciu's bound `empVar_le_sq_div_four`, fixed-time Bernstein weights
  `bernsteinFixedWeight`, fixed-time Hoeffding-type weights `hoeffdingFixedWeight`, anytime
  weights `anytimeWeight`, the fixed-time width bound `fixedTimeLengthBound` ($L_H(P)$), and the
  burn-in distortion constant `typeIConstant` ($C_{t_0}$).

## Main declarations

- `Papers.arxiv_2503_03567.eVarProcess`, `Papers.arxiv_2503_03567.eConfInterval`: e-variable
  process and sublevel confidence set.
- `Papers.arxiv_2503_03567.ciLower`, `Papers.arxiv_2503_03567.ciUpper`,
  `Papers.arxiv_2503_03567.ciLength`: endpoints and length of real subsets.
- `Papers.arxiv_2503_03567.OverlapDecision`, `Papers.arxiv_2503_03567.fixedTimeOverlapTest`,
  `Papers.arxiv_2503_03567.anytimeOverlapStep`,
  `Papers.arxiv_2503_03567.anytimeOverlapDecision`: fixed-time and sequential overlap tests.
- `Papers.arxiv_2503_03567.empMean`, `Papers.arxiv_2503_03567.empVar`,
  `Papers.arxiv_2503_03567.empVar_le_sq_div_four`: empirical moments and Popoviciu bound.
- `Papers.arxiv_2503_03567.bernsteinFixedWeight`,
  `Papers.arxiv_2503_03567.hoeffdingFixedWeight`, `Papers.arxiv_2503_03567.anytimeWeight`,
  `Papers.arxiv_2503_03567.fixedTimeLengthBound`, `Papers.arxiv_2503_03567.typeIConstant`:
  weight sequences and error-bound constants.

## Source correspondence

From `article.tex`:
- Section 2, Eq. (1), Algorithm 1: `eVarProcess`, `eConfInterval`, interval order relations,
  `OverlapDecision`, `fixedTimeOverlapTest`, `anytimeOverlapStep`, `anytimeOverlapDecision`,
  `bilateralReject`.
- Section 3.1, Eqs. (3)–(5): `empMean`, `empVar`, `bernsteinFixedWeight`, `hoeffdingFixedWeight`,
  `anytimeWeight`.
- Theorem 8, Eq. (6): `typeIConstant`, `fixedTimeLengthBound`, `fixedTimeLengthBoundLit`.
-/

@[expose] public section

open Filter Finset Function Set MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_03567

/-! ### Symmetric betting e-variable process and sublevel confidence sets -/

section EVariable

variable {Ω : Type*}

/-- The symmetric two-sided betting e-variable process
`E_n(z; X, W) = (1 / 2) * max(∏ k < n, (1 + W_k (X_k - z)), ∏ k < n, (1 - W_k (X_k - z)))`. -/
noncomputable def eVarProcess (X W : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) *
    max (∏ k ∈ range n, (1 + W k ω * (X k ω - z)))
      (∏ k ∈ range n, (1 - W k ω * (X k ω - z)))

/-- Definitional formula for `eVarProcess`. -/
lemma eVarProcess_def (X W : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) :
    eVarProcess X W z n ω =
      (1 / 2 : ℝ) *
        max (∏ k ∈ range n, (1 + W k ω * (X k ω - z)))
          (∏ k ∈ range n, (1 - W k ω * (X k ω - z))) :=
  rfl

/-- At time `n = 0`, `eVarProcess X W z 0 ω = 1 / 2`. -/
@[simp, grind =]
lemma eVarProcess_zero (X W : ℕ → Ω → ℝ) (z : ℝ) (ω : Ω) :
    eVarProcess X W z 0 ω = 1 / 2 := by
  simp [eVarProcess]

/-- Expresses `eVarProcess` in terms of `ProbabilityTheory.bettingWealthProcess` for `+W` and
`-W`. -/
theorem eVarProcess_eq_half_max_bettingWealthProcess (X W : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) :
    eVarProcess X W z n ω =
      (1 / 2 : ℝ) *
        max (bettingWealthProcess X W z n ω) (bettingWealthProcess X (-W) z n ω) := by
  simp only [eVarProcess, bettingWealthProcess_eq_prod, Pi.neg_apply, neg_mul, ← sub_eq_add_neg]

/-- The level-`(1 - α)` confidence set `C_n(α; X, W) = {z ∈ ℝ | E_n(z; X, W) ≤ 1 / α}`. -/
def eConfInterval (X W : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  {z : ℝ | eVarProcess X W z n ω ≤ 1 / α}

/-- Definitional expansion of `eConfInterval`. -/
lemma eConfInterval_def (X W : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    eConfInterval X W α n ω = {z : ℝ | eVarProcess X W z n ω ≤ 1 / α} :=
  rfl

/-- Membership characterization for `eConfInterval`. -/
@[simp, grind =]
lemma mem_eConfInterval_iff {X W : ℕ → Ω → ℝ} {α : ℝ} {n : ℕ} {ω : Ω} {z : ℝ} :
    z ∈ eConfInterval X W α n ω ↔ eVarProcess X W z n ω ≤ 1 / α :=
  Iff.rfl

end EVariable

/-! ### Interval endpoints, length, and visual overlap relations -/

section IntervalOrder

/-- Lower endpoint `inf I` of a real subset `I`. -/
noncomputable def ciLower (I : Set ℝ) : ℝ :=
  sInf I

/-- Definitional expansion of `ciLower`. -/
lemma ciLower_def (I : Set ℝ) : ciLower I = sInf I :=
  rfl

/-- Upper endpoint `sup I` of a real subset `I`. -/
noncomputable def ciUpper (I : Set ℝ) : ℝ :=
  sSup I

/-- Definitional expansion of `ciUpper`. -/
lemma ciUpper_def (I : Set ℝ) : ciUpper I = sSup I :=
  rfl

/-- Length `L(I) = sup I - inf I` of a real interval `I`. -/
noncomputable def ciLength (I : Set ℝ) : ℝ :=
  ciUpper I - ciLower I

/-- Definitional expansion of `ciLength`. -/
lemma ciLength_def (I : Set ℝ) : ciLength I = ciUpper I - ciLower I :=
  rfl

/-- For a closed bounded interval `Icc l u` with `l ≤ u`, `ciLower (Icc l u) = l`. -/
@[simp]
lemma ciLower_Icc {l u : ℝ} (h : l ≤ u) : ciLower (Icc l u) = l :=
  csInf_Icc h

/-- For a closed bounded interval `Icc l u` with `l ≤ u`, `ciUpper (Icc l u) = u`. -/
@[simp]
lemma ciUpper_Icc {l u : ℝ} (h : l ≤ u) : ciUpper (Icc l u) = u :=
  csSup_Icc h

/-- For a closed bounded interval `Icc l u` with `l ≤ u`, `ciLength (Icc l u) = u - l`. -/
@[simp]
lemma ciLength_Icc {l u : ℝ} (h : l ≤ u) : ciLength (Icc l u) = u - l := by
  simp [ciLength, h]

/-- Notation relation `I ≥ a`, meaning `inf I ≥ a`. -/
def intervalGeConst (I : Set ℝ) (a : ℝ) : Prop :=
  a ≤ ciLower I

/-- Definitional expansion of `intervalGeConst`. -/
lemma intervalGeConst_def (I : Set ℝ) (a : ℝ) : intervalGeConst I a = (a ≤ ciLower I) :=
  rfl

/-- Notation relation `I ≥ J + a`, meaning `inf I ≥ sup J + a`. -/
def intervalGeAdd (I J : Set ℝ) (a : ℝ) : Prop :=
  ciUpper J + a ≤ ciLower I

/-- Definitional expansion of `intervalGeAdd`. -/
lemma intervalGeAdd_def (I J : Set ℝ) (a : ℝ) :
    intervalGeAdd I J a = (ciUpper J + a ≤ ciLower I) :=
  rfl

/-- Notation relation `I ≤ J - a`, meaning `sup I ≤ inf J - a` (equivalently `J ≥ I + a`). -/
def intervalLeSub (I J : Set ℝ) (a : ℝ) : Prop :=
  ciUpper I ≤ ciLower J - a

/-- Definitional expansion of `intervalLeSub`. -/
lemma intervalLeSub_def (I J : Set ℝ) (a : ℝ) :
    intervalLeSub I J a = (ciUpper I ≤ ciLower J - a) :=
  rfl

/-- Strict separation `I < J`, meaning `sup I < inf J`. -/
def intervalLt (I J : Set ℝ) : Prop :=
  ciUpper I < ciLower J

/-- Definitional expansion of `intervalLt`. -/
lemma intervalLt_def (I J : Set ℝ) : intervalLt I J = (ciUpper I < ciLower J) :=
  rfl

/-- Strict separation `I > J`, meaning `sup J < inf I`. -/
def intervalGt (I J : Set ℝ) : Prop :=
  ciUpper J < ciLower I

/-- Definitional expansion of `intervalGt`. -/
lemma intervalGt_def (I J : Set ℝ) : intervalGt I J = (ciUpper J < ciLower I) :=
  rfl

/-- Overlap predicate `I ∩ J ≠ ∅`. -/
def intervalOverlap (I J : Set ℝ) : Prop :=
  (I ∩ J).Nonempty

/-- Definitional expansion of `intervalOverlap`. -/
lemma intervalOverlap_def (I J : Set ℝ) : intervalOverlap I J = (I ∩ J).Nonempty :=
  rfl

/-- For two closed bounded intervals `I = [l₁, u₁]` and `J = [l₂, u₂]`, `I ∪ J` has endpoints
`min l₁ l₂` and `max u₁ u₂` and length `max u₁ u₂ - min l₁ l₂`. -/
theorem ciLength_Icc_union_Icc {l₁ u₁ l₂ u₂ : ℝ} (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    ciLength (Icc l₁ u₁ ∪ Icc l₂ u₂) = max u₁ u₂ - min l₁ l₂ := by
  have hne₁ : (Icc l₁ u₁).Nonempty := nonempty_Icc.mpr h₁
  have hne₂ : (Icc l₂ u₂).Nonempty := nonempty_Icc.mpr h₂
  have hbddL₁ : BddBelow (Icc l₁ u₁) := bddBelow_Icc
  have hbddL₂ : BddBelow (Icc l₂ u₂) := bddBelow_Icc
  have hbddU₁ : BddAbove (Icc l₁ u₁) := bddAbove_Icc
  have hbddU₂ : BddAbove (Icc l₂ u₂) := bddAbove_Icc
  simp only [ciLength, ciUpper, ciLower, csSup_union hbddU₁ hne₁ hbddU₂ hne₂,
    csInf_union hbddL₁ hne₁ hbddL₂ hne₂, csSup_Icc h₁, csSup_Icc h₂, csInf_Icc h₁, csInf_Icc h₂]

end IntervalOrder

/-! ### Fixed-time and sequential overlap tests -/

section OverlapTests

/-- Possible decisions of the three-hypothesis overlap test (`H₁⁻`, `H₀`, `H₁⁺`) or `undecided`
prior to stopping in the sequential test. -/
inductive OverlapDecision : Type
  | decideH1Minus : OverlapDecision
  | decideH0 : OverlapDecision
  | decideH1Plus : OverlapDecision
  | undecided : OverlapDecision
  deriving DecidableEq, Repr

/-- Fixed-time test of overlap comparing two confidence intervals `C_X` and `C_Y`:
decides `H₁⁺` if `C_X > C_Y`, `H₁⁻` if `C_X < C_Y`, and `H₀` otherwise (when `C_X ∩ C_Y ≠ ∅`). -/
noncomputable def fixedTimeOverlapTest (C_X C_Y : Set ℝ) : OverlapDecision :=
  @ite _ (intervalGt C_X C_Y) (Classical.propDecidable _) .decideH1Plus
    (@ite _ (intervalLt C_X C_Y) (Classical.propDecidable _) .decideH1Minus .decideH0)

/-- Definitional expansion of `fixedTimeOverlapTest`. -/
lemma fixedTimeOverlapTest_def (C_X C_Y : Set ℝ) :
    fixedTimeOverlapTest C_X C_Y =
      @ite _ (intervalGt C_X C_Y) (Classical.propDecidable _) .decideH1Plus
        (@ite _ (intervalLt C_X C_Y) (Classical.propDecidable _) .decideH1Minus .decideH0) :=
  rfl

/-- Single-step decision rule of Algorithm 1 (anytime test of overlap) given current confidence
intervals `C_X` and `C_Y` and target effect size `Δ`. -/
noncomputable def anytimeOverlapStep (C_X C_Y : Set ℝ) (Δ : ℝ) : OverlapDecision :=
  @ite _ (intervalGt C_X C_Y) (Classical.propDecidable _) .decideH1Plus
    (@ite _ (intervalLt C_X C_Y) (Classical.propDecidable _) .decideH1Minus
      (@ite _ (intervalOverlap C_X C_Y ∧ ciLength (C_X ∪ C_Y) ≤ Δ)
        (Classical.propDecidable _) .decideH0 .undecided))

/-- Definitional expansion of `anytimeOverlapStep`. -/
lemma anytimeOverlapStep_def (C_X C_Y : Set ℝ) (Δ : ℝ) :
    anytimeOverlapStep C_X C_Y Δ =
      @ite _ (intervalGt C_X C_Y) (Classical.propDecidable _) .decideH1Plus
        (@ite _ (intervalLt C_X C_Y) (Classical.propDecidable _) .decideH1Minus
          (@ite _ (intervalOverlap C_X C_Y ∧ ciLength (C_X ∪ C_Y) ≤ Δ)
            (Classical.propDecidable _) .decideH0 .undecided)) :=
  rfl

/-- Sample counts `(n_s, m_s)` along a sequential sampling schedule `drawX : ℕ → Bool` starting
from burn-in `t₀` samples from each distribution (`drawX s = true` draws from `P`, `false` from
`Q`). -/
def sampleCounts (t₀ : ℕ) (drawX : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (t₀, t₀)
  | s + 1 =>
    let (n, m) := sampleCounts t₀ drawX s
    if drawX s then (n + 1, m) else (n, m + 1)

/-- At step `0` (end of burn-in), `sampleCounts t₀ drawX 0 = (t₀, t₀)`. -/
@[simp]
lemma sampleCounts_zero (t₀ : ℕ) (drawX : ℕ → Bool) :
    sampleCounts t₀ drawX 0 = (t₀, t₀) :=
  rfl

/-- Both sample counts in `sampleCounts t₀ drawX s` are always at least `t₀`. -/
theorem t0_le_sampleCounts (t₀ : ℕ) (drawX : ℕ → Bool) (s : ℕ) :
    t₀ ≤ (sampleCounts t₀ drawX s).1 ∧ t₀ ≤ (sampleCounts t₀ drawX s).2 := by
  induction s with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ s ih =>
    simp only [sampleCounts]
    split_ifs <;> exact ⟨by omega, by omega⟩

/-- Cumulative decision of Algorithm 1 up to step `s`: returns the first non-`undecided`
decision at some `k ≤ s`, or `undecided` if no stopping condition has triggered yet. -/
noncomputable def anytimeOverlapDecision {Ω : Type*} (C_X C_Y : ℕ → Ω → Set ℝ)
    (t₀ : ℕ) (drawX : ℕ → Ω → Bool) (Δ : ℝ) : ℕ → Ω → OverlapDecision
  | 0, ω => anytimeOverlapStep (C_X t₀ ω) (C_Y t₀ ω) Δ
  | s + 1, ω =>
    let prev := anytimeOverlapDecision C_X C_Y t₀ drawX Δ s ω
    if prev ≠ .undecided then prev
    else
      let (n, m) := sampleCounts t₀ (fun k ↦ drawX k ω) (s + 1)
      anytimeOverlapStep (C_X n ω) (C_Y m ω) Δ

/-- Bilateral test rejection rule (Remark 3): rejects `H₀` iff `C_X` and `C_Y` are disjoint. -/
def bilateralReject (C_X C_Y : Set ℝ) : Prop :=
  ¬ intervalOverlap C_X C_Y

/-- Definitional expansion of `bilateralReject`. -/
lemma bilateralReject_def (C_X C_Y : Set ℝ) :
    bilateralReject C_X C_Y = ¬ intervalOverlap C_X C_Y :=
  rfl

end OverlapTests

/-! ### Empirical moments, Popoviciu's bound, and calibrated weight sequences -/

section WeightsAndMoments

variable {Ω : Type*}

/-- Empirical mean `X̄_n = (1 / n) ∑_{k < n} X_k`. -/
noncomputable def empMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ range n, X k ω) / n

/-- Definitional formula for `empMean`. -/
lemma empMean_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empMean X n ω = (∑ k ∈ range n, X k ω) / n :=
  rfl

/-- Empirical variance `σ̂_n^2 = (1 / n) ∑_{k < n} (X_k - X̄_n)^2`. -/
noncomputable def empVar (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ range n, (X k ω - empMean X n ω) ^ 2) / n

/-- Definitional formula for `empVar`. -/
lemma empVar_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empVar X n ω = (∑ k ∈ range n, (X k ω - empMean X n ω) ^ 2) / n :=
  rfl

/-- Empirical variance is always nonnegative. -/
theorem empVar_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ empVar X n ω := by
  rw [empVar_def]
  exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Parallel-axis identity `∑_{k < n} (X_k - z)^2 = ∑_{k < n} (X_k - X̄_n)^2 + n (z - X̄_n)^2`. -/
theorem sum_sq_sub_eq_sum_sq_empMean_add (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (z : ℝ) :
    ∑ k ∈ range n, (X k ω - z) ^ 2 =
      ∑ k ∈ range n, (X k ω - empMean X n ω) ^ 2 + (n : ℝ) * (z - empMean X n ω) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsum : ∑ k ∈ range n, (X k ω - empMean X n ω) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, empMean]
    rw [mul_div_cancel₀ _ hn_pos, sub_self]
  calc
    ∑ k ∈ range n, (X k ω - z) ^ 2
        = ∑ k ∈ range n, ((X k ω - empMean X n ω) + (empMean X n ω - z)) ^ 2 := by
            refine sum_congr rfl fun k _ ↦ ?_; ring
    _ = ∑ k ∈ range n, ((X k ω - empMean X n ω) ^ 2 +
          2 * (empMean X n ω - z) * (X k ω - empMean X n ω) + (empMean X n ω - z) ^ 2) := by
            refine sum_congr rfl fun k _ ↦ ?_; ring
    _ = (∑ k ∈ range n, (X k ω - empMean X n ω) ^ 2) +
          2 * (empMean X n ω - z) * (∑ k ∈ range n, (X k ω - empMean X n ω)) +
          (n : ℝ) * (empMean X n ω - z) ^ 2 := by
            simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ = ∑ k ∈ range n, (X k ω - empMean X n ω) ^ 2 + (n : ℝ) * (z - empMean X n ω) ^ 2 := by
            rw [hsum]; ring

/-- **Popoviciu's inequality for empirical variance**: if `X k ω ∈ [a, b]` for all `k < n`, then
`empVar X n ω ≤ (b - a) ^ 2 / 4`. -/
theorem empVar_le_sq_div_four {X : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) :
    empVar X n ω ≤ (b - a) ^ 2 / 4 := by
  by_cases hn : n = 0
  · subst hn; simp only [empVar, range_zero, sum_empty, CharP.cast_eq_zero, div_zero]
    positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hab : a ≤ b := by
    obtain ⟨k, hk⟩ := nonempty_range_iff.mpr hn
    exact (hX k hk).1.trans (hX k hk).2
  set m := (a + b) / 2
  have h1 := sum_sq_sub_eq_sum_sq_empMean_add X n ω m
  have h2 : ∑ k ∈ range n, (X k ω - m) ^ 2 ≤ (n : ℝ) * ((b - a) ^ 2 / 4) := by
    calc
      ∑ k ∈ range n, (X k ω - m) ^ 2 ≤ ∑ _k ∈ range n, (b - a) ^ 2 / 4 := by
        refine sum_le_sum fun k hk ↦ ?_
        have hlo : -(b - a) / 2 ≤ X k ω - m := by dsimp only [m]; linarith [(hX k hk).1]
        have hhi : X k ω - m ≤ (b - a) / 2 := by dsimp only [m]; linarith [(hX k hk).2]
        have habs : |X k ω - m| ≤ (b - a) / 2 := abs_le.mpr ⟨by linarith, hhi⟩
        calc
          (X k ω - m) ^ 2 = |X k ω - m| ^ 2 := (sq_abs _).symm
          _ ≤ ((b - a) / 2) ^ 2 := by nlinarith [abs_nonneg (X k ω - m)]
          _ = (b - a) ^ 2 / 4 := by ring
      _ = (n : ℝ) * ((b - a) ^ 2 / 4) := by simp
  have h3 : ∑ k ∈ range n, (X k ω - empMean X n ω) ^ 2 ≤ (n : ℝ) * ((b - a) ^ 2 / 4) := by
    nlinarith [sq_nonneg (m - empMean X n ω)]
  rw [empVar_def, div_le_iff₀ hn_pos]
  linarith

/-- Fixed-time Bernstein-type predictable weight sequence (`Eq. (3)`):
`W_t(X) = 1 / ((b - a) + sqrt(n * σ̂_{t}^2 / (2 * log(2 / α))))` (with 0-indexed `t` using the
first `t` observations `X_0, ..., X_{t-1}`). -/
noncomputable def bernsteinFixedWeight (a b : ℝ) (n : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  1 / ((b - a) + Real.sqrt ((n : ℝ) * empVar X t ω / (2 * Real.log (2 / α))))

/-- Fixed-time Hoeffding-type deterministic weight (`Eq. (4)`):
`w_t^f = (1 / (b - a)) * (1 / (1 + sqrt(n / (8 * c^2 * log(2 / α)))))`. -/
noncomputable def hoeffdingFixedWeight (a b : ℝ) (n : ℕ) (c α : ℝ) : ℝ :=
  (1 / (b - a)) * (1 / (1 + Real.sqrt ((n : ℝ) / (8 * c ^ 2 * Real.log (2 / α)))))

/-- Anytime predictable weight sequence (`Eq. (5)`): for 0-indexed step `t`,
uses deterministic weights for `t < t₀` (corresponding to `1 ≤ t_1 ≤ t₀`) and variance-adaptive
capped weights for `t ≥ t₀` (corresponding to `t_1 > t₀`). -/
noncomputable def anytimeWeight (a b : ℝ) (t₀ : ℕ) (c α : ℝ) (X : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  let t₁ : ℝ := (t + 1 : ℕ)
  if t < t₀ then
    (1 / (b - a)) *
      (1 / (1 + Real.sqrt (t₁ * Real.log (t₁ + 1) / (8 * c ^ 2 * Real.log (2 / α)))))
  else
    min
      (1 /
        ((b - a) + Real.sqrt (t₁ * Real.log (1 + t₁) * empVar X t ω / (2 * Real.log (2 / α)))))
      ((1 / (b - a)) *
        (1 / (1 + Real.sqrt ((t₀ : ℝ) * Real.log (t₁ + 1) / (8 * c ^ 2 * Real.log (2 / α))))))

/-- Fixed-time Hoeffding width bound `L_H(P)` (`Eq. (6)`, with Popoviciu scaling `(b - a)^2` in
`n * v * (b - a)^2 / 8`). -/
noncomputable def fixedTimeLengthBound (a b : ℝ) (n : ℕ) (c α : ℝ) : ℝ :=
  let w := hoeffdingFixedWeight a b n c α
  let v := w ^ 2 / (1 - w * (b - a))
  2 * ((n : ℝ) * w - Real.sqrt ((n : ℝ) ^ 2 * w ^ 2 -
    2 * (n : ℝ) * v * ((n : ℝ) * v * (b - a) ^ 2 / 8 + Real.log (2 / α)))) / ((n : ℝ) * v)

/-- Literal unscaled fixed-time width expression `L_H^{lit}(P)` written in `Eq. (6)` (with
`n * v / 8` instead of `n * v * (b - a)^2 / 8`). -/
noncomputable def fixedTimeLengthBoundLit (a b : ℝ) (n : ℕ) (c α : ℝ) : ℝ :=
  let w := hoeffdingFixedWeight a b n c α
  let v := w ^ 2 / (1 - w * (b - a))
  2 * ((n : ℝ) * w - Real.sqrt ((n : ℝ) ^ 2 * w ^ 2 -
    2 * (n : ℝ) * v * ((n : ℝ) * v / 8 + Real.log (2 / α)))) / ((n : ℝ) * v)

/-- Burn-in weight-ratio constant `C_{t₀}` appearing in the Type I error bound (`Theorem 8`). -/
noncomputable def typeIConstant (a_P b_P a_Q b_Q : ℝ) (w_X w_Y : ℕ → ℝ) (t₀ : ℕ) : ℝ :=
  max
    ((∑ t ∈ range t₀, w_X t / (1 - w_X t * (b_P - a_P))) /
      (∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P))))
    ((∑ t ∈ range t₀, w_Y t / (1 - w_Y t * (b_Q - a_Q))) /
      (∑ t ∈ range t₀, w_Y t / (1 + w_Y t * (b_Q - a_Q))))

/-- Positivity and upper bound `0 < hoeffdingFixedWeight a b n c α` and
`hoeffdingFixedWeight a b n c α * (b - a) < 1` for `a < b`, `0 < n`, `0 < c`, `0 < α < 1`. -/
theorem hoeffdingFixedWeight_pos_and_mul_lt_one {a b c α : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < hoeffdingFixedWeight a b n c α ∧
      hoeffdingFixedWeight a b n c α * (b - a) < 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlog : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  have hden_pos : 0 < 8 * c ^ 2 * Real.log (2 / α) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / (8 * c ^ 2 * Real.log (2 / α))) :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hn) hden_pos)
  have h1_pos : 0 < 1 + Real.sqrt ((n : ℝ) / (8 * c ^ 2 * Real.log (2 / α))) := by linarith
  refine ⟨?_, ?_⟩
  · unfold hoeffdingFixedWeight; positivity
  · unfold hoeffdingFixedWeight
    rw [one_div_mul_eq_div, div_mul_cancel₀ _ hba.ne', div_lt_one h1_pos]
    linarith

end WeightsAndMoments

end Papers.arxiv_2503_03567
