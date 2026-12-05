module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Boneh, Shay Golan, Matan Kraus,
   "Deterministic Longest Common Subsequence Approximation in Near-Linear Time",
   arXiv:2507.22486, https://arxiv.org/abs/2507.22486. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22486.Defs
public import Papers.arxiv_2507_22486.PatienceLIS
public import Papers.arxiv_2507_22486.Warmup
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Better Algorithm: `O(n^{3/4} log n)`-Approximation (`alg:better`, Section 4)

Formalizes Section 4 (`sec:main`, `main.tex:562-706`) of Boneh, Golan, and Kraus,
*Deterministic Longest Common Subsequence Approximation in Near-Linear Time*
(`arXiv:2507.22486`).

## Main definitions

* `betterApproxLCSWith`, `betterApproxLCS`: Algorithm 2 (`Better-Approx-LCS(x, y)`,
  `alg:better`, `main.tex:569-582`), iterating over powers of two `f = 2^i` for
  `0 ≤ i ≤ ⌊log₂(|x| + |y|)⌋`, projecting `x` to symbols of frequency at least `f`, and
  invoking `approxLCSWith`.
* `mainApproxLCSWith`, `mainApproxLCS`: exact `lcs` for bounded small inputs
  `|x| + |y| < 2^200` and `betterApproxLCSWith` for `|x| + |y| ≥ 2^200`, matching the
  literal unit-constant ratio `|LCS(x, y)| / (n^{3/4} log₂ n)` of Theorem `thm:main`
  (`main.tex:214-216`) for all inputs while incurring only constant overhead on small inputs.

## Main results

* `exists_good_freq_bucket`: **Lemma `lem:goodf`** (`main.tex:610-626`), proving by
  pigeonhole over dyadic frequency buckets `[2^i, 2^{i+1})` that some `i ≤ ⌊log₂ n⌋` satisfies
  `|Project(L, Σ_{[f..2f)}(L))| ≥ |L| / (2 log₂ n)`.
* `exists_good_iteration_better`: **Claim `lem:notbadexists_better`** (`main.tex:676-705`),
  showing that under the Section 4 hypotheses there is a peeling iteration with
  `|LIS_{π^i}(y)| ≥ n^t / 200`.
* `betterApproxLCSWith_correct`, `betterApproxLCS_correct`: correctness of Algorithm 2.
* `betterApproxLCSWith_approx`, `betterApproxLCS_approx`: explicit `O(n^{3/4} log n)`
  approximation guarantee `|L| ≥ |LCS(x, y)| / (max(200, log₂ n) · n^{3/4})` (and
  `200 · n^{3/4} · log₂ n`) for all `|x| + |y| ≥ 2`.
* `mainApproxLCSWith_approx`, `mainApproxLCS_approx`: literal unit-constant guarantee
  `|L| ≥ |LCS(x, y)| / (n^{3/4} log₂ n)` for all sequences `x, y` with `|x| + |y| ≥ 2`.
-/

namespace Papers.arxiv_2507_22486

open Cslib.Algorithms.Lean.EditDistance
open scoped List

public section

variable {α : Type*} [DecidableEq α]

/-! ### Lemma `lem:goodf`: Dyadic Frequency Bucketing -/

private theorem nat_log_two_add_one_le_two_logb {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← hlog2]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have h2 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
    have hlogpow : Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) = (Nat.log 2 n : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [← hlogpow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
  push_cast
  linarith

/-- **Lemma `lem:goodf`** (`main.tex:610-626`): for any sequence `L` of length at most `n`
(with `n ≥ 2`), there exists `i ≤ ⌊log₂ n⌋` such that for `f = 2 ^ i`,
`|Project(L, Σ_{[f..2f)}(L))| ≥ |L| / (2 log₂ n)`. -/
theorem exists_good_freq_bucket {L : List α} {n : ℕ} (hn : 2 ≤ n) (hL : L.length ≤ n) :
    ∃ i ≤ Nat.log 2 n,
      (L.length : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤
        ((project L (freqInRange L (2 ^ i) (2 * 2 ^ i))).length : ℝ) := by
  have hlog_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [← hlog2]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith
  let I : Finset ℕ := Finset.range (Nat.log 2 n + 1)
  have hmaps : ∀ σ ∈ L.toFinset, Nat.log 2 (L.count σ) ∈ I := by
    intro σ hσ
    rw [Finset.mem_range]
    have hle : L.count σ ≤ n := List.count_le_length.trans hL
    exact Nat.lt_succ_of_le (Nat.log_mono_right hle)
  have hfiber : ∀ i ∈ I,
      (L.toFinset.filter fun σ => Nat.log 2 (L.count σ) = i) =
        freqInRange L (2 ^ i) (2 * 2 ^ i) := by
    intro i _
    ext σ
    rw [Finset.mem_filter, List.mem_toFinset, mem_freqInRange]
    constructor
    · rintro ⟨hmem, hlog⟩
      have hc_pos : 0 < L.count σ := List.count_pos_iff.mpr hmem
      have hlo : 2 ^ i ≤ L.count σ := hlog ▸ Nat.pow_log_le_self 2 (Nat.ne_of_gt hc_pos)
      have hhi : L.count σ < 2 * 2 ^ i := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L.count σ)
        rw [hlog, pow_succ'] at this
        exact this
      exact ⟨hmem, hlo, hhi⟩
    · rintro ⟨hmem, hlo, hhi⟩
      refine ⟨hmem, ?_⟩
      have h1 : i ≤ Nat.log 2 (L.count σ) := Nat.le_log_of_pow_le (by decide) hlo
      have h2 : Nat.log 2 (L.count σ) < i + 1 := by
        rw [Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt (List.count_pos_iff.mpr hmem))]
        simpa [pow_succ'] using hhi
      omega
  have hsum :
      L.length = ∑ i ∈ I, (project L (freqInRange L (2 ^ i) (2 * 2 ^ i))).length := by
    rw [length_eq_sum_count L, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hfiber i hi, length_project_eq_sum_count]
    have hfilt : L.toFinset.filter (· ∈ freqInRange L (2 ^ i) (2 * 2 ^ i)) =
        freqInRange L (2 ^ i) (2 * 2 ^ i) := by
      ext σ
      rw [Finset.mem_filter, List.mem_toFinset, mem_freqInRange]
      tauto
    rw [hfilt]
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := by
    simp only [I, Finset.card_range]
    positivity
  have hpigeon : ∃ i ∈ I,
      (L.length : ℝ) / (I.card : ℝ) ≤
        ((project L (freqInRange L (2 ^ i) (2 * 2 ^ i))).length : ℝ) := by
    by_contra hall
    push Not at hall
    have hneI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hlt :
        ∑ i ∈ I, ((project L (freqInRange L (2 ^ i) (2 * 2 ^ i))).length : ℝ) <
          ∑ _i ∈ I, (L.length : ℝ) / (I.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hneI hall
    have hsumR :
        ∑ i ∈ I, ((project L (freqInRange L (2 ^ i) (2 * 2 ^ i))).length : ℝ) =
          (L.length : ℝ) := by
      exact_mod_cast hsum.symm
    rw [hsumR, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard_pos)] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, hiI, hi_ge⟩ := hpigeon
  have hi_le : i ≤ Nat.log 2 n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiI)
  refine ⟨i, hi_le, ?_⟩
  have hcard_le : (I.card : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    simpa [I] using nat_log_two_add_one_le_two_logb hn
  have hdiv :
      (L.length : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ (L.length : ℝ) / (I.card : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcard_pos hcard_le
  exact hdiv.trans hi_ge

/-! ### Algorithm 2 (`alg:better`: `Better-Approx-LCS(x, y)`) -/

/-- Auxiliary fold over dyadic frequency indices `is` returning the longest candidate produced
by `approxLCSWith alds (project x (freqAtLeast x (2 ^ i))) y`. -/
def betterLoop (alds : List α → List α → List α) (x y : List α) :
    List ℕ → List α → List α
  | [], best => best
  | i :: rest, best =>
    let x' := project x (freqAtLeast x (2 ^ i))
    let cand := approxLCSWith alds x' y
    betterLoop alds x y rest (pickLonger best cand)

private theorem betterLoop_sublist {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) {x y : List α} :
    ∀ (is : List ℕ) (best : List α), best <+ x → best <+ y →
      betterLoop alds x y is best <+ x ∧ betterLoop alds x y is best <+ y
  | [], _, hbx, hby => ⟨hbx, hby⟩
  | i :: rest, best, hbx, hby => by
    unfold betterLoop
    set x' := project x (freqAtLeast x (2 ^ i))
    obtain ⟨hcx', hcy⟩ := approxLCSWith_correct halds x' y
    have hcx : approxLCSWith alds x' y <+ x := hcx'.trans (project_sublist x _)
    exact betterLoop_sublist halds rest _
      (pickLonger_sublist hbx hcx) (pickLonger_sublist hby hcy)

private theorem le_length_betterLoop_init (alds : List α → List α → List α) (x y : List α) :
    ∀ (is : List ℕ) (best : List α), best.length ≤ (betterLoop alds x y is best).length
  | [], _ => le_rfl
  | i :: rest, best => by
    unfold betterLoop
    exact (le_length_pickLonger_left best _).trans (le_length_betterLoop_init alds x y rest _)

private theorem le_length_betterLoop_of_mem (alds : List α → List α → List α) (x y : List α) :
    ∀ (is : List ℕ) (best : List α) {i : ℕ}, i ∈ is →
      (approxLCSWith alds (project x (freqAtLeast x (2 ^ i))) y).length ≤
        (betterLoop alds x y is best).length
  | [], _, _, hi => nomatch hi
  | j :: rest, best, i, hi => by
    unfold betterLoop
    rcases List.mem_cons.mp hi with rfl | hrest
    · exact (le_length_pickLonger_right best _).trans (le_length_betterLoop_init alds x y rest _)
    · exact le_length_betterLoop_of_mem alds x y rest _ hrest

/-- Algorithm 2 (`Better-Approx-LCS(x, y)`, `alg:better`, `main.tex:569-582`) parameterized by
any `2`-approx LDS subroutine `alds`. -/
def betterApproxLCSWith (alds : List α → List α → List α) (x y : List α) : List α :=
  betterLoop alds x y (List.range (Nat.log 2 (x.length + y.length) + 1)) []

/-- Concrete unconditional Algorithm 2 (`Better-Approx-LCS(x, y)`) instantiated with exact
patience-sorting `LDS`. -/
def betterApproxLCS (x y : List α) : List α :=
  betterApproxLCSWith patienceLDSBy x y

/-- Correctness of `betterApproxLCSWith` (`main.tex:590-592`): the returned sequence is a
common subsequence of `x` and `y`. -/
theorem betterApproxLCSWith_correct {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) (x y : List α) :
    betterApproxLCSWith alds x y <+ x ∧ betterApproxLCSWith alds x y <+ y :=
  betterLoop_sublist halds _ [] (List.nil_sublist x) (List.nil_sublist y)

/-- Correctness of the concrete unconditional `betterApproxLCS` algorithm. -/
theorem betterApproxLCS_correct (x y : List α) :
    betterApproxLCS x y <+ x ∧ betterApproxLCS x y <+ y :=
  betterApproxLCSWith_correct isTwoApproxLDS_patienceLDSBy x y

/-- Every dyadic bucket index `i ≤ ⌊log₂(|x| + |y|)⌋` contributes its candidate from
`approxLCSWith alds (project x (freqAtLeast x (2 ^ i))) y` to `betterApproxLCSWith`. -/
theorem length_approxLCSWith_le_betterApproxLCSWith (alds : List α → List α → List α)
    (x y : List α) {i : ℕ} (hi : i ≤ Nat.log 2 (x.length + y.length)) :
    (approxLCSWith alds (project x (freqAtLeast x (2 ^ i))) y).length ≤
      (betterApproxLCSWith alds x y).length := by
  unfold betterApproxLCSWith
  exact le_length_betterLoop_of_mem alds x y _ [] (List.mem_range.mpr (Nat.lt_succ_of_le hi))

/-! ### Claim `lem:notbadexists_better` and Section 4 Approximation Ratio -/

/-- **Claim `lem:notbadexists_better`** (`main.tex:676-705`): given `n ≥ 2`, a projected string
`x'` of length at most `n` in which every occurring symbol appears at least `f` times
(`1 ≤ f ≤ n^{1/4}`), `0 < t ≤ 1/4`, and a `π`-decreasing common subsequence `D` of `x'` and
`y` with `|D| ≥ n^{3/4} / (4 f)`, some peeling iteration `i` satisfies `x^i ≠ []` and
`|LIS_{π^i}(y)| ≥ n^t / 200`. -/
theorem exists_good_iteration_better {alds : List α → List α} {π x' y D : List α}
    {n f : ℕ} {t : ℝ}
    (hn : 2 ≤ n) (hx'_len : x'.length ≤ n)
    (hf_pos : 1 ≤ f) (hf_le : (f : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (hx'_freq : ∀ a ∈ x', f ≤ x'.count a)
    (ht_le : t ≤ 1 / 4)
    (hx'_sub_π : ∀ a ∈ x', a ∈ π)
    (halds : IsTwoApproxLDS π alds)
    (hDx' : D <+ x') (hDy : D <+ y) (hD_dec : D.Pairwise (fun a b => orderBy π b a))
    (hD_ge : (n : ℝ) ^ ((3 : ℝ) / 4) / (4 * (f : ℝ)) ≤ (D.length : ℝ)) :
    ∃ i : ℕ, peelState alds x' i ≠ [] ∧
      (n : ℝ) ^ t / 200 ≤ (lisLengthBy (peelSeq alds x' i) y : ℝ) := by
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := le_of_lt hn_gt_one
  have hf_real_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have h14_gt_one : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_lt_rpow hn_gt_one (by norm_num)
  have h34_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
  by_contra hall
  push Not at hall
  let z : ℕ := Nat.floor (25 * (n : ℝ) ^ ((1 : ℝ) / 4))
  have hz_le : (z : ℝ) ≤ 25 * (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Nat.floor_le (by positivity)
  have hz_gt : 24 * (n : ℝ) ^ ((1 : ℝ) / 4) < (z : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (25 * (n : ℝ) ^ ((1 : ℝ) / 4))
    linarith
  have hstep_total :
      25 * (n : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ t / 200) ≤
        (n : ℝ) ^ ((3 : ℝ) / 4) / (8 * (f : ℝ)) := by
    have hpow_le : (n : ℝ) ^ ((1 : ℝ) / 4 + t) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge_one (by linarith)
    have hmul :
        (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ t * (f : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      calc
        (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ t * (f : ℝ)
            = (n : ℝ) ^ ((1 : ℝ) / 4 + t) * (f : ℝ) := by rw [Real.rpow_add hn_pos]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul hpow_le hf_le (le_of_lt hf_real_pos)
              (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hn_pos]; norm_num
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (f : ℝ))]
    linarith
  have hD_lower_all : ∀ j ≤ z,
      (n : ℝ) ^ ((3 : ℝ) / 4) / (8 * (f : ℝ)) ≤ ((peelD alds x' D j).length : ℝ) ∧
      peelState alds x' j ≠ [] := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hbad : ∀ k < j, (lisLengthBy (peelSeq alds x' k) y : ℝ) < (n : ℝ) ^ t / 200 :=
        fun k hk => hall k (ih k hk (le_trans (le_of_lt hk) hj)).2
      have hDj := peelD_length_lower halds hDy hD_dec j hbad
      have hj_le : (j : ℝ) ≤ 25 * (n : ℝ) ^ ((1 : ℝ) / 4) :=
        (by exact_mod_cast hj : (j : ℝ) ≤ (z : ℝ)).trans hz_le
      have hnt_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ t / 200 := by positivity
      have hj_loss : (j : ℝ) * ((n : ℝ) ^ t / 200) ≤
          25 * (n : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ t / 200) :=
        mul_le_mul_of_nonneg_right hj_le hnt_nonneg
      have hhalf : (n : ℝ) ^ ((3 : ℝ) / 4) / (4 * (f : ℝ)) =
          2 * ((n : ℝ) ^ ((3 : ℝ) / 4) / (8 * (f : ℝ))) := by ring
      have hDj_ge : (n : ℝ) ^ ((3 : ℝ) / 4) / (8 * (f : ℝ)) ≤
          ((peelD alds x' D j).length : ℝ) := by
        linarith
      have hDj_pos : (0 : ℝ) < ((peelD alds x' D j).length : ℝ) :=
        lt_of_lt_of_le (by positivity) hDj_ge
      have hne : peelState alds x' j ≠ [] := by
        intro hnil
        have hsub := peelD_sublist_peelState alds hDx' j
        rw [hnil] at hsub
        have hDnil : peelD alds x' D j = [] := List.sublist_nil.mp hsub
        rw [hDnil, List.length_nil, Nat.cast_zero] at hDj_pos
        exact lt_irrefl _ hDj_pos
      exact ⟨hDj_ge, hne⟩
  have hDmem : ∀ a ∈ D, a ∈ π := fun a ha => hx'_sub_π a (hDx'.subset ha)
  have hsum_bound := peelState_length_sum_bound halds hDx' hDmem hD_dec hx'_freq z
  have hsum_lower :
      (z : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 4) / (8 * (f : ℝ))) ≤
        ∑ j ∈ Finset.range z, ((peelD alds x' D j).length : ℝ) := by
    calc
      (z : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 4) / (8 * (f : ℝ)))
          = ∑ _j ∈ Finset.range z, ((n : ℝ) ^ ((3 : ℝ) / 4) / (8 * (f : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range z, ((peelD alds x' D j).length : ℝ) :=
          Finset.sum_le_sum fun j hj => (hD_lower_all j (le_of_lt (Finset.mem_range.mp hj))).1
  have hprod_ge :
      (z : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) / 16 ≤
        (∑ j ∈ Finset.range z, ((peelD alds x' D j).length : ℝ)) * (f : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsum_lower (le_of_lt hf_real_pos)
    have hdiv :
        (z : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 4) / (8 * (f : ℝ))) * (f : ℝ) / 2 =
          (z : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) / 16 := by
      field_simp [ne_of_gt hf_real_pos]
      ring
    linarith
  have hz_prod_gt : (3 : ℝ) / 2 * (n : ℝ) < (z : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) / 16 := by
    have h14_34 : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul := mul_lt_mul_of_pos_right hz_gt h34_pos
    nlinarith
  have hx'_le_n : (x'.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hx'_len
  have hstate_nonneg : (0 : ℝ) ≤ ((peelState alds x' z).length : ℝ) := Nat.cast_nonneg _
  linarith

/-- Existence of a single dyadic bucket `i ≤ ⌊log₂(|x| + |y|)⌋` (independent of the `2`-approx
LDS subroutine `alds`) whose `approxLCSWith` candidate achieves the `max(200, log₂ n) · n^{3/4}`
approximation guarantee (`main.tex:628-675`). -/
theorem exists_dyadic_approxLCSWith_approx {x y : List α} (hn : 2 ≤ x.length + y.length) :
    ∃ i ≤ Nat.log 2 (x.length + y.length),
      ∀ (alds : List α → List α → List α), (∀ π, IsTwoApproxLDS π (alds π)) →
        (lcsLength x y : ℝ) ≤
          max 200 (Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) *
            ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
            ((approxLCSWith alds (project x (freqAtLeast x (2 ^ i))) y).length : ℝ) := by
  set n : ℕ := x.length + y.length
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_ge_one : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hlog2_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have h34_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
  have hmax_ge_200 : (200 : ℝ) ≤ max 200 (Real.logb 2 (n : ℝ)) := le_max_left _ _
  have hmax_ge_log : Real.logb 2 (n : ℝ) ≤ max 200 (Real.logb 2 (n : ℝ)) := le_max_right _ _
  by_cases h0 : lcsLength x y = 0
  · refine ⟨0, Nat.zero_le _, fun _ _ => ?_⟩
    rw [h0, Nat.cast_zero]
    positivity
  · have hpos : 0 < lcsLength x y := Nat.pos_of_ne_zero h0
    by_cases hsmall : (lcsLength x y : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4)
    · refine ⟨0, Nat.zero_le _, fun alds _ => ?_⟩
      have hproj1 : project x (freqAtLeast x (2 ^ 0)) = x := by
        refine project_eq_self_of_subset fun a ha => ?_
        rw [mem_freqAtLeast, pow_zero]
        exact ⟨ha, List.count_pos_iff.mpr ha⟩
      rw [hproj1]
      have hout1 : (1 : ℝ) ≤ ((approxLCSWith alds x y).length : ℝ) := by
        exact_mod_cast (one_le_length_bestMatch_of_pos_lcsLength hpos).trans
          (length_bestMatch_le_approxLCSWith alds x y)
      have hfactor_ge : (n : ℝ) ^ ((3 : ℝ) / 4) ≤
          max 200 (Real.logb 2 (n : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
        nlinarith
      nlinarith
    · push Not at hsmall
      set L := lcs x y
      obtain ⟨hLx, hLy, hLlen⟩ := lcs_spec x y
      have hL_le_n : L.length ≤ n := by
        rw [hLlen]
        exact (lcsLength_le_left x y).trans (Nat.le_add_right _ _)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
      have hlcs_pos : (0 : ℝ) < (lcsLength x y : ℝ) := Nat.cast_pos.mpr hpos
      have hlcs_le_n : (lcsLength x y : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (hLlen ▸ hL_le_n)
      let t : ℝ := Real.log (lcsLength x y : ℝ) / Real.log (n : ℝ) - 3 / 4
      have hpow_eq : (lcsLength x y : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4 + t) := by
        have hexp : (3 : ℝ) / 4 + t = Real.log (lcsLength x y : ℝ) / Real.log (n : ℝ) := by
          simp only [t]; ring
        rw [hexp, Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ (ne_of_gt hlogn_pos),
          Real.exp_log hlcs_pos]
      have ht_pos : 0 < t := by
        have hlt : Real.log ((n : ℝ) ^ ((3 : ℝ) / 4)) < Real.log (lcsLength x y : ℝ) :=
          Real.log_lt_log h34_pos hsmall
        rw [Real.log_rpow hn_pos] at hlt
        have hdiv : (3 : ℝ) / 4 < Real.log (lcsLength x y : ℝ) / Real.log (n : ℝ) :=
          (lt_div_iff₀ hlogn_pos).mpr hlt
        simp only [t]; linarith
      have ht_le : t ≤ 1 / 4 := by
        have hle : Real.log (lcsLength x y : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hlcs_pos hlcs_le_n
        have hdiv : Real.log (lcsLength x y : ℝ) / Real.log (n : ℝ) ≤ 1 :=
          (div_le_one hlogn_pos).mpr hle
        simp only [t]; linarith
      have hprod : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ t = (lcsLength x y : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← hpow_eq]
      have hnt_pos : (0 : ℝ) < (n : ℝ) ^ t := Real.rpow_pos_of_pos hn_pos t
      -- Apply `lem:goodf` to `L`.
      obtain ⟨idx, hidx_le, hbucket⟩ := exists_good_freq_bucket hn hL_le_n
      refine ⟨idx, hidx_le, fun alds halds => ?_⟩
      set f : ℕ := 2 ^ idx
      set L' := project L (freqInRange L f (2 * f))
      set x' := project x (freqAtLeast x f)
      set out := approxLCSWith alds x' y
      have hf_pos : 1 ≤ f := Nat.one_le_pow idx 2 (by decide)
      have hf_real_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have hL'_pos : (0 : ℝ) < (L'.length : ℝ) := by
        have hdiv_pos : (0 : ℝ) < (L.length : ℝ) / (2 * Real.logb 2 (n : ℝ)) := by
          rw [hLlen]; positivity
        exact lt_of_lt_of_le hdiv_pos hbucket
      have hL'_ne : L' ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil, Nat.cast_zero] at hL'_pos
        exact lt_irrefl _ hL'_pos
      have hL'_sub_x' : L' <+ x' := by
        have hsub_sets : freqInRange L f (2 * f) ⊆ freqAtLeast x f := by
          intro σ hσ
          rw [mem_freqInRange] at hσ
          rw [mem_freqAtLeast]
          exact ⟨hLx.subset hσ.1, hσ.2.1.trans (hLx.count_le σ)⟩
        exact (project_sublist_of_subset L hsub_sets).trans
          (project_sublist_of_sublist hLx (freqAtLeast x f))
      have hL'_sub_y : L' <+ y := (project_sublist L _).trans hLy
      have hx'_freq : ∀ a ∈ x', f ≤ x'.count a := by
        intro a ha
        obtain ⟨_, haf⟩ := mem_project.mp ha
        rw [count_project]
        simp only [haf, ↓reduceIte]
        exact (Finset.mem_filter.mp haf).2
      have hx'_len : x'.length ≤ n :=
        (project_sublist x _).length_le.trans (Nat.le_add_right _ _)
      -- Case `f ≥ n^{1/4}`: `BestMatch(x', y)` already achieves an `n^{3/4}`-approximation.
      by_cases hf_big : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (f : ℝ)
      · obtain ⟨σ, hσL'⟩ := List.exists_mem_of_ne_nil L' hL'_ne
        have hσ_freq : f ≤ L'.count σ := by
          obtain ⟨_, hσ_rng⟩ := mem_project.mp hσL'
          rw [count_project]
          simp only [hσ_rng, ↓reduceIte]
          exact (Finset.mem_filter.mp hσ_rng).2.1
        have hbm_ge : f ≤ (bestMatch x' y).length :=
          hσ_freq.trans (count_le_length_bestMatch_of_sublist hL'_sub_x' hL'_sub_y σ)
        have hnt_le_f : (n : ℝ) ^ t ≤ (f : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt_one) ht_le).trans hf_big
        have hout_ge : (n : ℝ) ^ t ≤ (out.length : ℝ) := by
          have h1 : f ≤ out.length := hbm_ge.trans (length_bestMatch_le_approxLCSWith alds x' y)
          exact hnt_le_f.trans (by exact_mod_cast h1)
        have h1 : (lcsLength x y : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (out.length : ℝ) := by
          nlinarith
        nlinarith
      · -- Case `f < n^{1/4}`: analyze `RF(L')` via Erdős–Szekeres and `lem:notbadexists_better`.
        push Not at hf_big
        set R := rf L'
        set π := rf x'
        have hR_sub_L' : R <+ L' := rf_sublist L'
        have hR_sub_x' : R <+ x' := hR_sub_L'.trans hL'_sub_x'
        have hR_sub_y : R <+ y := hR_sub_L'.trans hL'_sub_y
        have hR_sub_π : ∀ a ∈ R, a ∈ π := fun a ha => mem_rf.mpr (hR_sub_x'.subset ha)
        -- `|R| > |L'| / (2 f) ≥ n^{3/4 + t} / (4 f log₂ n)`.
        have hR_gt :
            (n : ℝ) ^ ((3 : ℝ) / 4 + t) / (4 * (f : ℝ) * Real.logb 2 (n : ℝ)) < (R.length : ℝ) := by
          have hcnt_lt : ∀ σ ∈ L', (L'.count σ : ℝ) < (2 * (f : ℝ)) := by
            intro σ hσ
            obtain ⟨_, hσ_rng⟩ := mem_project.mp hσ
            rw [count_project]
            simp only [hσ_rng, ↓reduceIte]
            have hlt_nat : L.count σ < 2 * f := (Finset.mem_filter.mp hσ_rng).2.2
            exact_mod_cast hlt_nat
          have hlt := length_lt_mul_rf_of_forall_count_lt hL'_ne hcnt_lt
          have hL'_ge : (n : ℝ) ^ ((3 : ℝ) / 4 + t) / (2 * Real.logb 2 (n : ℝ)) ≤
              (L'.length : ℝ) := by
            rw [← hpow_eq, ← hLlen]
            exact hbucket
          have hmul_lt :
              (n : ℝ) ^ ((3 : ℝ) / 4 + t) / (2 * Real.logb 2 (n : ℝ)) <
                (R.length : ℝ) * (2 * (f : ℝ)) := lt_of_le_of_lt hL'_ge hlt
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (f : ℝ) * Real.logb 2 (n : ℝ))]
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.logb 2 (n : ℝ))).mp hmul_lt
          linarith
        by_cases hlis_ge :
            (n : ℝ) ^ t / Real.logb 2 (n : ℝ) ≤ (lisLengthBy π R : ℝ)
        · have hmono : lisLengthBy π R ≤ lisLengthBy π y := lisLengthBy_mono_sublist hR_sub_y
          have hout_ge_nat : lisLengthBy π R ≤ out.length :=
            hmono.trans (lisLengthBy_le_approxLCSWith alds x' y)
          have hout_ge : (n : ℝ) ^ t / Real.logb 2 (n : ℝ) ≤ (out.length : ℝ) :=
            hlis_ge.trans (by exact_mod_cast hout_ge_nat)
          have hmul : (n : ℝ) ^ t ≤ Real.logb 2 (n : ℝ) * (out.length : ℝ) := by
            linarith [(div_le_iff₀ hlog2_pos).mp hout_ge]
          have h1 : (lcsLength x y : ℝ) ≤
              Real.logb 2 (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * (out.length : ℝ) := by
            nlinarith
          have h2 : Real.logb 2 (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * (out.length : ℝ) ≤
              max 200 (Real.logb 2 (n : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4) * (out.length : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmax_ge_log (le_of_lt h34_pos))
              (Nat.cast_nonneg _)
          exact h1.trans h2
        · push Not at hlis_ge
          have hes : (R.length : ℝ) ≤
              (lisLengthBy π R : ℝ) * (ldsLengthBy π R : ℝ) := by
            exact_mod_cast erdos_szekeres_orderBy (nodup_rf L') hR_sub_π
          have hR_pos : (0 : ℝ) < (R.length : ℝ) := lt_trans (by positivity) hR_gt
          have hlds_pos : (0 : ℝ) < (ldsLengthBy π R : ℝ) := by
            by_contra hle
            have h0 : (ldsLengthBy π R : ℝ) = 0 :=
              le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
            rw [h0, mul_zero] at hes
            linarith
          have hlds_ge : (n : ℝ) ^ ((3 : ℝ) / 4) / (4 * (f : ℝ)) ≤ (ldsLengthBy π R : ℝ) := by
            have hlt1 :
                (n : ℝ) ^ ((3 : ℝ) / 4 + t) / (4 * (f : ℝ) * Real.logb 2 (n : ℝ)) <
                  ((n : ℝ) ^ t / Real.logb 2 (n : ℝ)) * (ldsLengthBy π R : ℝ) :=
              lt_of_lt_of_le (lt_of_lt_of_le hR_gt hes)
                (le_of_lt (mul_lt_mul_of_pos_right hlis_ge hlds_pos))
            have hfact :
                (n : ℝ) ^ ((3 : ℝ) / 4 + t) / (4 * (f : ℝ) * Real.logb 2 (n : ℝ)) =
                  ((n : ℝ) ^ t / Real.logb 2 (n : ℝ)) *
                    ((n : ℝ) ^ ((3 : ℝ) / 4) / (4 * (f : ℝ))) := by
              rw [Real.rpow_add hn_pos]
              field_simp [ne_of_gt hf_real_pos, ne_of_gt hlog2_pos]
            rw [hfact] at hlt1
            exact le_of_lt (lt_of_mul_lt_mul_left hlt1 (by positivity))
          set D := patienceLDSBy π R
          obtain ⟨hDsub, hDdec, hDlen⟩ := patienceLDSBy_spec π R
          have hDR : D <+ R := hDsub.trans (project_sublist R _)
          have hD_ge : (n : ℝ) ^ ((3 : ℝ) / 4) / (4 * (f : ℝ)) ≤ (D.length : ℝ) := by
            rw [hDlen]; exact hlds_ge
          obtain ⟨i, hi_ne, hi_good⟩ :=
            exists_good_iteration_better hn hx'_len hf_pos (le_of_lt hf_big) hx'_freq ht_le
              (fun a ha => mem_rf.mpr ha) (halds π) (hDR.trans hR_sub_x')
              (hDR.trans hR_sub_y) hDdec hD_ge
          have hpeel_le : lisLengthBy (peelSeq (alds π) x' i) y ≤ out.length :=
            lisLengthBy_peelSeq_le_approxLCSWith (halds π) y hi_ne
          have hout_ge : (n : ℝ) ^ t / 200 ≤ (out.length : ℝ) :=
            hi_good.trans (by exact_mod_cast hpeel_le)
          have h1 : (lcsLength x y : ℝ) ≤ 200 * (n : ℝ) ^ ((3 : ℝ) / 4) * (out.length : ℝ) := by
            nlinarith
          have h2 : 200 * (n : ℝ) ^ ((3 : ℝ) / 4) * (out.length : ℝ) ≤
              max 200 (Real.logb 2 (n : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4) * (out.length : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmax_ge_200 (le_of_lt h34_pos))
              (Nat.cast_nonneg _)
          exact h1.trans h2

/-- Main approximation guarantee of Algorithm 2 (`alg:better`, `main.tex:628-675`):
for any `2`-approx LDS subroutine `alds` and sequences `x, y` with `n = |x| + |y| ≥ 2`,
`|LCS(x, y)| ≤ max(200, log₂ n) * n^{3/4} * |Better-Approx-LCS(x, y)|`. -/
theorem betterApproxLCSWith_approx_max {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) {x y : List α}
    (hn : 2 ≤ x.length + y.length) :
    (lcsLength x y : ℝ) ≤
      max 200 (Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) *
        ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        ((betterApproxLCSWith alds x y).length : ℝ) := by
  obtain ⟨i, hi, hbound⟩ := exists_dyadic_approxLCSWith_approx (x := x) (y := y) hn
  have hle : ((approxLCSWith alds (project x (freqAtLeast x (2 ^ i))) y).length : ℝ) ≤
      ((betterApproxLCSWith alds x y).length : ℝ) := by
    exact_mod_cast length_approxLCSWith_le_betterApproxLCSWith alds x y hi
  have hnonneg :
      (0 : ℝ) ≤ max 200 (Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) *
        ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (0 : ℝ) ≤ max 200 (Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) :=
      le_trans (by norm_num) (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact mul_nonneg h1 h2
  exact (hbound alds halds).trans (mul_le_mul_of_nonneg_left hle hnonneg)

/-- Explicit `200 n^{3/4} log₂ n`-approximation guarantee for Algorithm 2 (`alg:better`)
valid for all `|x| + |y| ≥ 2`. -/
theorem betterApproxLCSWith_approx {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) {x y : List α}
    (hn : 2 ≤ x.length + y.length) :
    (lcsLength x y : ℝ) /
      (200 * ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) ≤
      ((betterApproxLCSWith alds x y).length : ℝ) := by
  set n : ℕ := x.length + y.length
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_ge_one : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hden_pos : (0 : ℝ) < 200 * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
    have h2 : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
    positivity
  rw [div_le_iff₀ hden_pos]
  have hmain := betterApproxLCSWith_approx_max halds hn
  have hmax_le : max 200 (Real.logb 2 (n : ℝ)) ≤ 200 * Real.logb 2 (n : ℝ) := by
    apply max_le <;> linarith
  have h34_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_nonneg (le_of_lt hn_pos) _
  have hmul :
      max 200 (Real.logb 2 (n : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4) *
        ((betterApproxLCSWith alds x y).length : ℝ) ≤
      ((betterApproxLCSWith alds x y).length : ℝ) *
        (200 * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ)) := by
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmax_le h34_nonneg)
      (Nat.cast_nonneg (betterApproxLCSWith alds x y).length)
    linarith
  exact hmain.trans hmul

/-- For all inputs with `|x| + |y| ≥ 2 ^ 200`, `betterApproxLCSWith` directly achieves the
unit-constant `n^{3/4} log₂ n`-approximation bound of Theorem `thm:main`. -/
theorem betterApproxLCSWith_approx_large {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) {x y : List α}
    (hn : 2 ^ 200 ≤ x.length + y.length) :
    (lcsLength x y : ℝ) /
      (((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) ≤
      ((betterApproxLCSWith alds x y).length : ℝ) := by
  set n : ℕ := x.length + y.length
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 200) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog200 : (200 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpowR : (2 : ℝ) ^ (200 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlogpow : Real.logb 2 ((2 : ℝ) ^ (200 : ℕ)) = (200 : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [← hlogpow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
    have h2 : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
    positivity
  rw [div_le_iff₀ hden_pos]
  have hmain := betterApproxLCSWith_approx_max halds hn2
  rw [max_eq_right hlog200] at hmain
  linarith

/-- Unconditional `200 n^{3/4} log₂ n`-approximation theorem for `betterApproxLCS`. -/
theorem betterApproxLCS_approx {x y : List α} (hn : 2 ≤ x.length + y.length) :
    (lcsLength x y : ℝ) /
      (200 * ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) ≤
      ((betterApproxLCS x y).length : ℝ) :=
  betterApproxLCSWith_approx isTwoApproxLDS_patienceLDSBy hn

/-! ### Unit-Constant Algorithm Matching Literal Theorem `thm:main` -/

/-- Exact-for-bounded-inputs wrapper around `betterApproxLCSWith`: returns exact `lcs x y`
for `|x| + |y| < 2 ^ 200` and `betterApproxLCSWith alds x y` for `|x| + |y| ≥ 2 ^ 200`. -/
def mainApproxLCSWith (alds : List α → List α → List α) (x y : List α) : List α :=
  if x.length + y.length < 2 ^ 200 then lcs x y else betterApproxLCSWith alds x y

/-- Concrete unconditional main algorithm instantiated with `patienceLDSBy`. -/
def mainApproxLCS (x y : List α) : List α :=
  mainApproxLCSWith patienceLDSBy x y

/-- Correctness of `mainApproxLCSWith`: always returns a common subsequence of `x` and `y`. -/
theorem mainApproxLCSWith_correct {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) (x y : List α) :
    mainApproxLCSWith alds x y <+ x ∧ mainApproxLCSWith alds x y <+ y := by
  unfold mainApproxLCSWith
  split_ifs
  · exact ⟨(lcs_spec x y).1, (lcs_spec x y).2.1⟩
  · exact betterApproxLCSWith_correct halds x y

/-- Correctness of the concrete unconditional `mainApproxLCS` algorithm. -/
theorem mainApproxLCS_correct (x y : List α) :
    mainApproxLCS x y <+ x ∧ mainApproxLCS x y <+ y :=
  mainApproxLCSWith_correct isTwoApproxLDS_patienceLDSBy x y

/-- Literal unit-constant `n^{3/4} log₂ n`-approximation ratio of Theorem `thm:main`
(`main.tex:214-216`) for all inputs `x, y` with `|x| + |y| ≥ 2`. -/
theorem mainApproxLCSWith_approx {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) {x y : List α}
    (hn : 2 ≤ x.length + y.length) :
    (lcsLength x y : ℝ) /
      (((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) ≤
      ((mainApproxLCSWith alds x y).length : ℝ) := by
  unfold mainApproxLCSWith
  split_ifs with hsmall
  · rw [(lcs_spec x y).2.2]
    set n : ℕ := x.length + y.length
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h34_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow hn_ge_one (by norm_num)
    have hlog2_ge_one : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    have hden_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) := by
      nlinarith
    exact div_le_self (Nat.cast_nonneg _) hden_ge_one
  · exact betterApproxLCSWith_approx_large halds (Nat.le_of_not_lt hsmall)

/-- Unconditional unit-constant `n^{3/4} log₂ n`-approximation ratio for `mainApproxLCS`. -/
theorem mainApproxLCS_approx {x y : List α} (hn : 2 ≤ x.length + y.length) :
    (lcsLength x y : ℝ) /
      (((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) ≤
      ((mainApproxLCS x y).length : ℝ) :=
  mainApproxLCSWith_approx isTwoApproxLDS_patienceLDSBy hn

end

end Papers.arxiv_2507_22486
