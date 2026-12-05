module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Shaw, Kuldeep S. Meel, "Approximate
   SMT Counting Beyond Discrete Domains", arXiv:2507.18612, https://arxiv.org/abs/2507.18612,
   DOI: https://doi.org/10.1109/DAC63849.2025.11133351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18612.Algorithm
public import Papers.arxiv_2507_18612.Analysis
public import Papers.arxiv_2507_18612.Defs
public import Papers.arxiv_2507_18612.HashFamilies
public import Papers.arxiv_2507_18612.Ladder
public import Papers.arxiv_2507_18612.Probability
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 of `pact`, Query Complexity, and Concrete `QF_BVLRA` Witnesses

This module proves **Theorem 1** of *"Approximate SMT Counting Beyond Discrete Domains"*
(`arXiv:2507.18612`, `main.tex:521-524`) for all three pairwise independent hash families
(`ℋ_xor`, `ℋ_shift`, `ℋ_prime`), together with:

* `Papers.arxiv_2507_18612.pact_approx_guarantee`: the `(ε, δ)` multiplicative approximation
  guarantee `Pr[c / (1 + ε) ≤ est ≤ (1 + ε) * c] ≥ 1 - δ` for every hybrid SMT formula `F`,
  every `ε > 0`, every `δ ∈ (0, 1]`, and every `fam ∈ {ℋ_xor, ℋ_shift, ℋ_prime}`.
* `Papers.arxiv_2507_18612.pact_query_complexity_bigO`: explicit asymptotic bound
  `O(log₂(totalBitWidth w) * (1 / ε²) * log₂(1 / δ))` on the number of SMT solver calls.
* `Papers.arxiv_2507_18612.theorem_1`: combined statement of Theorem 1 (`main.tex:521-524`).
* `Papers.arxiv_2507_18612.BVLRAFormula`: a genuine syntactic `QF_BVLRA` (bitvectors + linear
  real arithmetic) hybrid SMT formula language with semantic evaluation, used to exhibit both:
  * `Papers.arxiv_2507_18612.pact_nonvacuity_witness`: a non-degenerate `QF_BVLRA` formula with
    uncountable continuous fibers and `70 ≥ 61 = pactThreshNat 1` projected solutions satisfying
    all hypotheses of `theorem_1` in the nontrivial hashing regime.
  * `Papers.arxiv_2507_18612.literal_fixLastHash_counterexample_concrete`: a concrete `QF_BVLRA`
    formula with `61` projected solutions on which the literal Algorithm 2 pseudocode
    (`main.tex:442-461`) returns `⊥` with probability strictly greater than `9 / 10`.
-/

public section

namespace Papers.arxiv_2507_18612

open Finset Cslib.Probability
open scoped BigOperators

/-! ### Part 1: `(ε, δ)` Multiplicative Approximation Guarantee -/

section Theorem1

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem toOuterMeasure_map_apply {α β : Type*} (π : PMF α) (g : α → β) (E : Set β) :
    (π.map g).toOuterMeasure E = π.toOuterMeasure (g ⁻¹' E) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  simp only [Set.indicator_apply, PMF.map_apply]
  calc ∑' b, (if b ∈ E then ∑' a, if b = g a then π a else 0 else 0)
      = ∑' b, ∑' a, (if b ∈ E then (if b = g a then π a else 0) else 0) := by
          congr 1; ext b; split_ifs <;> simp
    _ = ∑' a, ∑' b, (if b ∈ E then (if b = g a then π a else 0) else 0) :=
          tsum_comm
    _ = ∑' a, (if a ∈ g ⁻¹' E then π a else 0) := by
          congr 1; ext a
          have h : ∀ b, (if b ∈ E then (if b = g a then π a else 0) else 0) =
              if b = g a then (if g a ∈ E then π a else 0) else 0 := by
            intro b
            by_cases hb : b = g a
            · subst hb; split_ifs <;> rfl
            · simp [hb]
          simp_rw [h, tsum_ite_eq]
          rfl

/-- **Theorem 1, Part 1 (`main.tex:521-522`)**: for any hybrid SMT formula `F` over discrete
bitvector projection variables `S` and arbitrary continuous/mixed variables `Cont`, any sound and
complete SMT oracle `oracle`, any `ε > 0`, any `δ ∈ (0, 1]`, and any hash family
`fam ∈ {ℋ_xor, ℋ_shift, ℋ_prime}`, the estimate returned by `pact` satisfies
`Pr[c / (1 + ε) ≤ est ≤ (1 + ε) * c] ≥ 1 - δ` where `c = |Sol(F)_{↓ S}|`. -/
public theorem pact_approx_guarantee {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (fam : HashFamilyKind) :
    1 - δ ≤ ((pactDist F oracle ε δ fam).toOuterMeasure
      {est : ℕ | IsApproxCount F.projectedCount ε (est : ℝ)}).toReal := by
  classical
  set t : ℕ := pactIters δ fam
  set q : PMF (IterSeed w fam (pactMaxDepth w)) :=
    Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam (pactMaxDepth w))
  set π : PMF (Fin t → IterSeed w fam (pactMaxDepth w)) :=
    Cslib.Probability.PMF.pi fun _ : Fin t => q
  set Good : Set ℕ := {est : ℕ | IsApproxCount F.projectedCount ε (est : ℝ)}
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (pactDist F oracle ε δ fam) Good
  suffices hfail : ((pactDist F oracle ε δ fam).toOuterMeasure Goodᶜ).toReal ≤ δ by linarith
  have hmap : (pactDist F oracle ε δ fam).toOuterMeasure Goodᶜ =
      π.toOuterMeasure {seeds | ¬ IsApproxCount F.projectedCount ε
        ((pactRun F oracle ε δ fam seeds).1 : ℝ)} := by
    exact toOuterMeasure_map_apply π (fun seeds => (pactRun F oracle ε δ fam seeds).1) Goodᶜ
  rw [hmap]
  by_cases hsmall : F.projectedCount < pactThreshNat ε
  · have hempty : {seeds : Fin t → IterSeed w fam (pactMaxDepth w) |
        ¬ IsApproxCount F.projectedCount ε ((pactRun F oracle ε δ fam seeds).1 : ℝ)} = ∅ := by
      ext seeds
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
        pactRun_fst_of_lt F oracle ε δ fam seeds hsmall]
      exact isApproxCount_self F.projectedCount hε
    rw [hempty]
    simp [hδ0.le]
  · push Not at hsmall
    have hset_eq : {seeds : Fin t → IterSeed w fam (pactMaxDepth w) |
        ¬ IsApproxCount F.projectedCount ε ((pactRun F oracle ε δ fam seeds).1 : ℝ)} =
        {seeds : Fin t → IterSeed w fam (pactMaxDepth w) |
          ¬ ((F.projectedCount : ℝ) / (1 + ε) ≤
              (findMedian (fun k =>
                (pactSingleIter F oracle ε fam (pactMaxDepth w) (seeds k)).1) : ℝ) ∧
            (findMedian (fun k =>
              (pactSingleIter F oracle ε fam (pactMaxDepth w) (seeds k)).1) : ℝ) ≤
              (1 + ε) * (F.projectedCount : ℝ))} := by
      ext seeds
      simp only [Set.mem_ofPred_eq, pactRun_fst_of_le F oracle ε δ fam seeds hsmall,
        isApproxCount_iff]
      rfl
    rw [hset_eq]
    have ht_pos : 0 < t := pactIters_pos hδ0 hδ1 fam
    let est1 : IterSeed w fam (pactMaxDepth w) → ℕ :=
      fun seed => (pactSingleIter F oracle ε fam (pactMaxDepth w) seed).1
    have hset1 : {s : IterSeed w fam (pactMaxDepth w) |
        ¬ ((F.projectedCount : ℝ) / (1 + ε) ≤ (est1 s : ℝ) ∧
          (est1 s : ℝ) ≤ (1 + ε) * (F.projectedCount : ℝ))} =
        {seed : IterSeed w fam (pactMaxDepth w) |
          ¬ IsApproxCount F.projectedCount ε
            ((pactSingleIter F oracle ε fam (pactMaxDepth w) seed).1 : ℝ)} := by
      ext s
      simp only [Set.mem_ofPred_eq, est1, isApproxCount_iff]
    cases fam with
    | xor =>
      have hsingle : (q.toOuterMeasure {s | ¬ ((F.projectedCount : ℝ) / (1 + ε) ≤ (est1 s : ℝ) ∧
          (est1 s : ℝ) ≤ (1 + ε) * (F.projectedCount : ℝ))}).toReal ≤ (9 / 25 : ℝ) := by
        rw [hset1]
        exact singleIter_fail_prob_xor F oracle hε hsmall
      have hK_bound : (4 * (9 / 25 : ℝ) * (1 - 9 / 25)) ^ 17 ≤ (1 / 4 : ℝ) := by norm_num
      have ht_ge : ((17 : ℕ) : ℝ) * Real.logb 2 (3 / δ) ≤ (t : ℝ) := by
        change (17 : ℝ) * Real.logb 2 (3 / δ) ≤ (Nat.ceil (17 * Real.logb 2 (3 / δ)) : ℝ)
        exact Nat.le_ceil _
      exact median_fail_prob_le_delta q est1 (p := 9 / 25) (K := 17) (by norm_num) (by norm_num)
        hδ0 hδ1 (by norm_num) hK_bound ht_pos ht_ge hsingle
    | shift =>
      have hsingle : (q.toOuterMeasure {s | ¬ ((F.projectedCount : ℝ) / (1 + ε) ≤ (est1 s : ℝ) ∧
          (est1 s : ℝ) ≤ (1 + ε) * (F.projectedCount : ℝ))}).toReal ≤ (189 / 500 : ℝ) := by
        rw [hset1]
        exact singleIter_fail_prob_shift F oracle hε hsmall
      have hK_bound : (4 * (189 / 500 : ℝ) * (1 - 189 / 500)) ^ 23 ≤ (1 / 4 : ℝ) := by norm_num
      have ht_ge : ((23 : ℕ) : ℝ) * Real.logb 2 (3 / δ) ≤ (t : ℝ) := by
        change (23 : ℝ) * Real.logb 2 (3 / δ) ≤ (Nat.ceil (23 * Real.logb 2 (3 / δ)) : ℝ)
        exact Nat.le_ceil _
      exact median_fail_prob_le_delta q est1 (p := 189 / 500) (K := 23) (by norm_num)
        (by norm_num) hδ0 hδ1 (by norm_num) hK_bound ht_pos ht_ge hsingle
    | prime =>
      have hsingle : (q.toOuterMeasure {s | ¬ ((F.projectedCount : ℝ) / (1 + ε) ≤ (est1 s : ℝ) ∧
          (est1 s : ℝ) ≤ (1 + ε) * (F.projectedCount : ℝ))}).toReal ≤ (189 / 500 : ℝ) := by
        rw [hset1]
        exact singleIter_fail_prob_prime F oracle hε hsmall
      have hK_bound : (4 * (189 / 500 : ℝ) * (1 - 189 / 500)) ^ 23 ≤ (1 / 4 : ℝ) := by norm_num
      have ht_ge : ((23 : ℕ) : ℝ) * Real.logb 2 (3 / δ) ≤ (t : ℝ) := by
        change (23 : ℝ) * Real.logb 2 (3 / δ) ≤ (Nat.ceil (23 * Real.logb 2 (3 / δ)) : ℝ)
        exact Nat.le_ceil _
      exact median_fail_prob_le_delta q est1 (p := 189 / 500) (K := 23) (by norm_num)
        (by norm_num) hδ0 hδ1 (by norm_num) hK_bound ht_pos ht_ge hsingle

/-! ### Part 2: Asymptotic SMT Oracle Query Complexity (`O(log |S| * ε⁻² * log(1/δ))`) -/

/-- **Theorem 1, Part 2 (`main.tex:523`)**: there is a universal constant `C > 0` such that for
every hybrid SMT formula `F` with discrete projection bit-width `totalBitWidth w ≥ 2`, every
`ε ∈ (0, 1]`, every `δ ∈ (0, 1 / 2]`, every hash family `fam`, and every random seed vector
`seeds`, `pact` makes at most `C * log₂(totalBitWidth w) * (1 / ε²) * log₂(1 / δ)` SMT solver
calls. -/
public theorem pact_query_complexity_bigO :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : Type*} [Fintype S] [DecidableEq S] {w : S → ℕ} {Cont : Type*}
        (F : HybridFormula S w Cont) (oracle : SMTOracle F)
        {ε δ : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2)
        (_hw : 2 ≤ totalBitWidth w) (fam : HashFamilyKind)
        (seeds : Fin (pactIters δ fam) → IterSeed w fam (pactMaxDepth w)),
        ((pactRun F oracle ε δ fam seeds).2 : ℝ) ≤
          C * Real.logb 2 (totalBitWidth w : ℝ) * (1 / ε ^ 2) * Real.logb 2 (1 / δ) := by
  refine ⟨70000, by norm_num, ?_⟩
  intro S _ _ w Cont F oracle ε δ hε0 hε1 hδ0 hδ1 hw fam seeds
  have hdet : ((pactRun F oracle ε δ fam seeds).2 : ℝ) ≤
      (1 + (pactIters δ fam : ℝ) *
        (2 * (Nat.log 2 (pactMaxDepth w) : ℝ) + 4 + ((numSubLevels fam - 1 : ℕ) : ℝ))) *
        (pactThreshNat ε : ℝ) := by
    exact_mod_cast pactRun_calls_le F oracle ε δ fam seeds
  -- Bound 1: `pactThreshNat ε ≤ 82 / ε ^ 2`.
  have hthresh_le : (pactThreshNat ε : ℝ) ≤ 82 / ε ^ 2 := pactThreshNat_le_div_sq hε0 hε1
  -- Bound 2: `1 ≤ Real.logb 2 (1 / δ)` and `pactIters δ fam ≤ 70 * Real.logb 2 (1 / δ)`.
  have hlogδ_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 / δ) := by
    have h2 : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (1 / δ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  have hiters_le : (pactIters δ fam : ℝ) ≤ 70 * Real.logb 2 (1 / δ) := by
    have hlog3 : Real.logb 2 3 ≤ 2 := by
      have h4 : Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) = 2 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
      calc Real.logb 2 3 ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := h4
    have hlog3δ : Real.logb 2 (3 / δ) ≤ 3 * Real.logb 2 (1 / δ) := by
      have hmul : (3 : ℝ) / δ = 3 * (1 / δ) := by ring
      rw [hmul, Real.logb_mul (by norm_num) (one_div_pos.mpr hδ0).ne']
      linarith
    have hlog3δ_pos : 0 ≤ Real.logb 2 (3 / δ) := by
      have h1 : (1 : ℝ) ≤ 3 / δ := by rw [le_div_iff₀ hδ0]; linarith
      exact Real.logb_nonneg (by norm_num) h1
    cases fam with
    | xor =>
      have hc : (pactIters δ .xor : ℝ) < 17 * Real.logb 2 (3 / δ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    | shift =>
      have hc : (pactIters δ .shift : ℝ) < 23 * Real.logb 2 (3 / δ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    | prime =>
      have hc : (pactIters δ .prime : ℝ) < 23 * Real.logb 2 (3 / δ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
  -- Bound 3: `1 ≤ Real.logb 2 (totalBitWidth w)` and inner loop `≤ 12 * Real.logb 2 N`.
  set N : ℝ := (totalBitWidth w : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hw
  have hlogN_ge1 : (1 : ℝ) ≤ Real.logb 2 N := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hN2
  have hnatlog_le : (Nat.log 2 (pactMaxDepth w) : ℝ) ≤ 2 * Real.logb 2 N := by
    have hpos : 0 < pactMaxDepth w := one_le_pactMaxDepth w
    have hpow_nat : 2 ^ Nat.log 2 (pactMaxDepth w) ≤ pactMaxDepth w :=
      Nat.pow_log_le_self 2 hpos.ne'
    have hpowR : (2 : ℝ) ^ Nat.log 2 (pactMaxDepth w) ≤ 2 * N := by
      have h1 : ((2 ^ Nat.log 2 (pactMaxDepth w) : ℕ) : ℝ) ≤ (totalBitWidth w + 2 : ℕ) := by
        rw [← pactMaxDepth_eq_add_two w]
        exact Nat.cast_le.mpr hpow_nat
      push_cast at h1
      linarith
    have hlog_pow : Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (pactMaxDepth w)) =
        (Nat.log 2 (pactMaxDepth w) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    have h2N : Real.logb 2 (2 * N) = 1 + Real.logb 2 N := by
      rw [Real.logb_mul (by norm_num) (by linarith),
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
    rw [hlog_pow, h2N] at hmono
    linarith
  have hsub_le4 : ((numSubLevels fam - 1 : ℕ) : ℝ) ≤ 4 := by
    exact_mod_cast numSubLevels_sub_one_le fam
  have hinner_le : 2 * (Nat.log 2 (pactMaxDepth w) : ℝ) + 4 + ((numSubLevels fam - 1 : ℕ) : ℝ) ≤
      12 * Real.logb 2 N := by linarith
  have hprod_le : 1 + (pactIters δ fam : ℝ) *
      (2 * (Nat.log 2 (pactMaxDepth w) : ℝ) + 4 + ((numSubLevels fam - 1 : ℕ) : ℝ)) ≤
      841 * Real.logb 2 N * Real.logb 2 (1 / δ) := by
    have hmul : (pactIters δ fam : ℝ) *
        (2 * (Nat.log 2 (pactMaxDepth w) : ℝ) + 4 + ((numSubLevels fam - 1 : ℕ) : ℝ)) ≤
        (70 * Real.logb 2 (1 / δ)) * (12 * Real.logb 2 N) :=
      mul_le_mul hiters_le hinner_le (by positivity) (by positivity)
    have h1_le : (1 : ℝ) ≤ Real.logb 2 N * Real.logb 2 (1 / δ) :=
      one_le_mul_of_one_le_of_one_le hlogN_ge1 hlogδ_ge1
    nlinarith
  calc ((pactRun F oracle ε δ fam seeds).2 : ℝ)
      ≤ (1 + (pactIters δ fam : ℝ) *
          (2 * (Nat.log 2 (pactMaxDepth w) : ℝ) + 4 + ((numSubLevels fam - 1 : ℕ) : ℝ))) *
          (pactThreshNat ε : ℝ) := hdet
    _ ≤ (841 * Real.logb 2 N * Real.logb 2 (1 / δ)) * (82 / ε ^ 2) :=
        mul_le_mul hprod_le hthresh_le (Nat.cast_nonneg _) (by positivity)
    _ ≤ 70000 * Real.logb 2 N * (1 / ε ^ 2) * Real.logb 2 (1 / δ) := by
        have hfac : 0 ≤ Real.logb 2 N * (1 / ε ^ 2) * Real.logb 2 (1 / δ) := by positivity
        have heq : (841 * Real.logb 2 N * Real.logb 2 (1 / δ)) * (82 / ε ^ 2) =
            68962 * (Real.logb 2 N * (1 / ε ^ 2) * Real.logb 2 (1 / δ)) := by ring
        rw [heq]
        nlinarith

/-! ### Combined Statement of Theorem 1 (`main.tex:521-524`) -/

/-- **Theorem 1 (`arXiv:2507.18612`, `main.tex:521-524`)**: for any hybrid SMT formula `F` over
discrete bitvector projection variables `S` and arbitrary continuous/mixed variables `Cont`, any
sound and complete SMT oracle `oracle`, any `ε > 0`, any `δ ∈ (0, 1]`, and any hash family
`fam ∈ {ℋ_xor, ℋ_shift, ℋ_prime}`:
1. `pact` returns a `(1 + ε)`-approximation to `c = |Sol(F)_{↓ S}|` with probability at least
   `1 - δ`;
2. on every random seed vector, `pact` makes at most
   `(1 + pactIters δ fam * (2 * ⌊log₂(totalBitWidth w + 2)⌋ + 4 + (numSubLevels fam - 1)))`
   times `pactThreshNat ε` calls to the SMT oracle (which is
   `O(log₂(totalBitWidth w) * (1 / ε²) * log₂(1 / δ))` by `pact_query_complexity_bigO`). -/
public theorem theorem_1 {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (fam : HashFamilyKind) :
    1 - δ ≤ ((pactDist F oracle ε δ fam).toOuterMeasure
      {est : ℕ | IsApproxCount F.projectedCount ε (est : ℝ)}).toReal ∧
    ∀ seeds : Fin (pactIters δ fam) → IterSeed w fam (pactMaxDepth w),
      (pactRun F oracle ε δ fam seeds).2 ≤
        (1 + pactIters δ fam *
          (2 * Nat.log 2 (pactMaxDepth w) + 4 + (numSubLevels fam - 1))) * pactThreshNat ε :=
  ⟨pact_approx_guarantee F oracle hε hδ0 hδ1 fam,
   fun seeds => pactRun_calls_le F oracle ε δ fam seeds⟩

end Theorem1

/-! ### Concrete Syntactic `QF_BVLRA` Carrier, Non-Vacuity Witness, and Concrete Refutation -/

section ConcreteBVLRA

/-- A genuine quantifier-free hybrid `QF_BVLRA` SMT formula over discrete bitvector variables
`S` (of widths `w : S → ℕ`) and `m` continuous real variables `Fin m → ℝ` (`main.tex:374`). -/
public inductive BVLRAFormula (S : Type*) (w : S → ℕ) (m : ℕ) : Type _ where
  /-- Bitvector equality atom `x_v = c`. -/
  | bvEq (v : S) (val : BitVec (w v))
  /-- Hybrid linear real-arithmetic inequality `∑ j, a_j * y_j + ∑ v, b_v * toNat(x_v) ≤ rhs`. -/
  | lraLe (contCoeff : Fin m → ℚ) (bvCoeff : S → ℚ) (rhs : ℚ)
  /-- Logical conjunction. -/
  | and (φ ψ : BVLRAFormula S w m)
  /-- Logical disjunction. -/
  | or (φ ψ : BVLRAFormula S w m)
  /-- Logical negation. -/
  | not (φ : BVLRAFormula S w m)

/-- Standard Tarski semantics of a `QF_BVLRA` formula on a discrete bitvector assignment
`σ : ProjAssign w` and continuous real assignment `y : Fin m → ℝ`. -/
@[expose]
public def BVLRAFormula.eval {S : Type*} [Fintype S] {w : S → ℕ} {m : ℕ} :
    BVLRAFormula S w m → ProjAssign w → (Fin m → ℝ) → Prop
  | .bvEq v val, σ, _ => σ v = val
  | .lraLe a b rhs, σ, y =>
      (∑ j : Fin m, (a j : ℝ) * y j) + (∑ v : S, (b v : ℝ) * ((σ v).toNat : ℝ)) ≤ (rhs : ℝ)
  | .and φ ψ, σ, y => φ.eval σ y ∧ ψ.eval σ y
  | .or φ ψ, σ, y => φ.eval σ y ∨ ψ.eval σ y
  | .not φ, σ, y => ¬ φ.eval σ y

/-- Interpreting a syntactic `QF_BVLRA` formula as a `HybridFormula`. -/
@[expose]
public def BVLRAFormula.toHybridFormula {S : Type*} [Fintype S] {w : S → ℕ} {m : ℕ}
    (φ : BVLRAFormula S w m) : HybridFormula S w (Fin m → ℝ) where
  sol := {a | φ.eval a.1 a.2}

/-- Width profile for our concrete 4-variable 2-bit `QF_BVLRA` witness (`totalBitWidth = 8`). -/
@[expose]
public def witnessWidth : Fin 4 → ℕ := fun _ => 2

/-- Base-4 integer encoding of a 4-variable 2-bit assignment into `{0, ..., 255}`. -/
@[expose]
public def bv4Code (σ : ProjAssign witnessWidth) : ℕ :=
  (σ 0).toNat + 4 * (σ 1).toNat + 16 * (σ 2).toNat + 64 * (σ 3).toNat

/-- Inverse base-4 decoding from `{0, ..., 255}` to `ProjAssign witnessWidth`. -/
@[expose]
public def bv4OfNat (n : ℕ) : ProjAssign witnessWidth :=
  fun i => BitVec.ofNat 2 (n / 4 ^ i.val)

private theorem bv4Code_lt (σ : ProjAssign witnessWidth) : bv4Code σ < 256 := by
  have hlt : ∀ i : Fin 4, (σ i).toNat < 4 := fun i => (σ i).isLt
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  have h3 := hlt 3
  unfold bv4Code
  omega

private theorem bv4Code_bv4OfNat {n : ℕ} (hn : n < 256) : bv4Code (bv4OfNat n) = n := by
  have hto : ∀ (i : Fin 4) (k : ℕ), (bv4OfNat k i).toNat = (k / 4 ^ i.val) % 4 := fun i k => by
    change (BitVec.ofNat 2 (k / 4 ^ i.val)).toNat = _
    simp [BitVec.toNat_ofNat]
  unfold bv4Code
  rw [hto 0, hto 1, hto 2, hto 3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl]
  omega

private theorem bv4OfNat_bv4Code (σ : ProjAssign witnessWidth) : bv4OfNat (bv4Code σ) = σ := by
  have hto : ∀ (i : Fin 4) (k : ℕ), (bv4OfNat k i).toNat = (k / 4 ^ i.val) % 4 := fun i k => by
    change (BitVec.ofNat 2 (k / 4 ^ i.val)).toNat = _
    simp [BitVec.toNat_ofNat]
  have hlt : ∀ j : Fin 4, (σ j).toNat < 4 := fun j => (σ j).isLt
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  have h3 := hlt 3
  funext i
  apply BitVec.eq_of_toNat_eq
  rw [hto i]
  unfold bv4Code
  fin_cases i
  · change (_ / 4 ^ 0) % 4 = (σ 0).toNat; omega
  · change (_ / 4 ^ 1) % 4 = (σ 1).toNat; omega
  · change (_ / 4 ^ 2) % 4 = (σ 2).toNat; omega
  · change (_ / 4 ^ 3) % 4 = (σ 3).toNat; omega

/-- Concrete non-degenerate syntactic `QF_BVLRA` formula over 4 bitvector variables of width 2
and 2 real variables `(y_0, y_1)`:
`0 ≤ y_0 ∧ y_0 ≤ 1 ∧ y_1 ≤ x_0 + 4 x_1 + 16 x_2 + 64 x_3 ∧ x_0 + 4 x_1 + 16 x_2 + 64 x_3 ≤ N`.
Every satisfying discrete assignment has an uncountable 2D continuous fiber `[0, 1] × (-∞, code]`,
and for `N < 256` the exact projected model count is `N + 1`. -/
public def concreteBVLRA (N : ℕ) : BVLRAFormula (Fin 4) witnessWidth 2 :=
  .and
    (.and
      (.lraLe ![(-1 : ℚ), 0] (fun _ => 0) 0)
      (.lraLe ![(1 : ℚ), 0] (fun _ => 0) 1))
    (.and
      (.lraLe ![0, (1 : ℚ)] ![(-1 : ℚ), -4, -16, -64] 0)
      (.lraLe ![0, 0] ![(1 : ℚ), 4, 16, 64] (N : ℚ)))

private theorem concreteBVLRA_eval_iff (N : ℕ) (σ : ProjAssign witnessWidth) (y : Fin 2 → ℝ) :
    (concreteBVLRA N).eval σ y ↔ 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ y 1 ≤ (bv4Code σ : ℝ) ∧ bv4Code σ ≤ N := by
  simp only [concreteBVLRA, BVLRAFormula.eval, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat,
    Rat.cast_natCast, bv4Code, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    have hnat : (( (σ 0).toNat + 4 * (σ 1).toNat + 16 * (σ 2).toNat + 64 * (σ 3).toNat : ℕ) : ℝ) ≤
        (N : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp hnat
  · rintro ⟨h1, h2, h3, h4⟩
    have h4R : (((σ 0).toNat + 4 * (σ 1).toNat + 16 * (σ 2).toNat + 64 * (σ 3).toNat : ℕ) : ℝ) ≤
        (N : ℝ) := Nat.cast_le.mpr h4
    push_cast at h4R
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact projected model count of `concreteBVLRA N`: `N + 1` whenever `N < 256`. -/
public theorem concreteBVLRA_projectedCount {N : ℕ} (hN : N < 256) :
    (concreteBVLRA N).toHybridFormula.projectedCount = N + 1 := by
  rw [← HybridFormula.card_projectedSol]
  have hbij : (concreteBVLRA N).toHybridFormula.projectedSol.card =
    (Finset.range (N + 1)).card := by
    refine Finset.card_bij (fun σ _ => bv4Code σ) ?_ ?_ ?_
    · intro σ hσ
      rw [HybridFormula.mem_projectedSol_iff] at hσ
      obtain ⟨y, hy⟩ := hσ
      have h := (concreteBVLRA_eval_iff N σ y).mp hy
      exact Finset.mem_range.mpr (by omega)
    · intro σ₁ _ σ₂ _ h
      rw [← bv4OfNat_bv4Code σ₁, ← bv4OfNat_bv4Code σ₂, h]
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨bv4OfNat k, ?_, bv4Code_bv4OfNat (by omega)⟩
      rw [HybridFormula.mem_projectedSol_iff]
      refine ⟨![0, 0], (concreteBVLRA_eval_iff N (bv4OfNat k) ![0, 0]).mpr ?_⟩
      rw [bv4Code_bv4OfNat (by omega)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨le_rfl, zero_le_one, Nat.cast_nonneg k, by omega⟩
  rw [hbij, Finset.card_range]

/-- Computable sound and complete SMT oracle for `concreteBVLRA N` (`N < 256`). -/
public def concreteBVLRAOracle (N : ℕ) (hN : N < 256) :
    SMTOracle (concreteBVLRA N).toHybridFormula where
  solve P _ :=
    match (List.range (N + 1)).find? fun k => decide (P (bv4OfNat k)) with
    | some k => some (bv4OfNat k, ![0, 0])
    | none => none
  sound P _ a ha := by
    cases hf : (List.range (N + 1)).find? (fun k => decide (P (bv4OfNat k))) with
    | none => simp [hf] at ha
    | some k =>
      simp only [hf, Option.some.injEq] at ha
      subst ha
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      rw [List.mem_range] at hmem
      rw [decide_eq_true_eq] at hpred
      refine ⟨(concreteBVLRA_eval_iff N (bv4OfNat k) ![0, 0]).mpr ?_, hpred⟩
      rw [bv4Code_bv4OfNat (by omega)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨le_rfl, zero_le_one, Nat.cast_nonneg k, by omega⟩
  complete P _ hnone σ y hsy := by
    cases hf : (List.range (N + 1)).find? (fun k => decide (P (bv4OfNat k))) with
    | some k => simp [hf] at hnone
    | none =>
      have hall := List.find?_eq_none.mp hf
      have hcond := (concreteBVLRA_eval_iff N σ y).mp hsy.1
      have hmem : bv4Code σ ∈ List.range (N + 1) := List.mem_range.mpr (by omega)
      have hfalse := hall (bv4Code σ) hmem
      rw [bv4OfNat_bv4Code σ] at hfalse
      exact hfalse (decide_eq_true hsy.2)

/-- **Joint non-vacuity witness for Theorem 1 (`pact_approx_guarantee` and `theorem_1`)**:
the concrete hybrid `QF_BVLRA` formula `concreteBVLRA 69` has `totalBitWidth witnessWidth = 8 ≥ 2`,
uncountable continuous fibers (containing `[0, 1] × (-∞, 0]`), and `70 ≥ 61 = pactThreshNat 1`
projected solutions (entering the nontrivial hashing loop). For every hash family
`fam ∈ {ℋ_xor, ℋ_shift, ℋ_prime}`, `pact` at `ε = 1, δ = 1 / 4` satisfies the concrete
guarantee `3 / 4 ≤ Pr[35 ≤ est ≤ 140]`. -/
public theorem pact_nonvacuity_witness (fam : HashFamilyKind) :
    totalBitWidth witnessWidth = 8 ∧
    pactThreshNat 1 ≤ (concreteBVLRA 69).toHybridFormula.projectedCount ∧
    (∀ y₀ : ℝ, 0 ≤ y₀ → y₀ ≤ 1 →
      (concreteBVLRA 69).eval (bv4OfNat 0) ![y₀, 0]) ∧
    (3 / 4 : ℝ) ≤
      ((pactDist (concreteBVLRA 69).toHybridFormula (concreteBVLRAOracle 69 (by decide))
        1 (1 / 4) fam).toOuterMeasure
        {est : ℕ | (35 : ℝ) ≤ (est : ℝ) ∧ (est : ℝ) ≤ 140}).toReal := by
  have hwidth : totalBitWidth witnessWidth = 8 := by
    rw [show witnessWidth = fun _ => 2 from rfl, totalBitWidth_const]
    decide
  have hcnt : (concreteBVLRA 69).toHybridFormula.projectedCount = 70 :=
    concreteBVLRA_projectedCount (by decide)
  have hth : pactThreshNat 1 = 61 := pactThreshNat_one
  refine ⟨hwidth, by omega, ?_, ?_⟩
  · intro y₀ h0 h1
    rw [concreteBVLRA_eval_iff, bv4Code_bv4OfNat (by decide)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero]
    exact ⟨h0, h1, le_rfl, Nat.zero_le 69⟩
  · have hmain := pact_approx_guarantee (concreteBVLRA 69).toHybridFormula
      (concreteBVLRAOracle 69 (by decide)) (ε := 1) (δ := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) fam
    have hset : {est : ℕ | IsApproxCount (concreteBVLRA 69).toHybridFormula.projectedCount 1
        (est : ℝ)} = {est : ℕ | (35 : ℝ) ≤ (est : ℝ) ∧ (est : ℝ) ≤ 140} := by
      ext est
      simp only [Set.mem_ofPred_eq, isApproxCount_iff, hcnt]
      norm_num
    rw [hset] at hmain
    linarith

/-- **Concrete `QF_BVLRA` counterexample to literal Algorithm 2 (`main.tex:442-461`)**:
on the concrete hybrid `QF_BVLRA` formula `concreteBVLRA 60` (`projectedCount = 61 = pactThreshNat`
at `ε = 1`, so `C[0] = ⊤` enters the hashing loop) with computable oracle `concreteBVLRAOracle 60`,
over uniformly random seeds `IterSeed witnessWidth .shift (pactMaxDepth witnessWidth)`, the event
that `C[1] < 61` (invoking `FixLastHash` at `i = 1`) **and** literal Algorithm 2 returns `⊥`
(`none`) occurs with probability strictly greater than `9 / 10`. -/
public theorem literal_fixLastHash_counterexample_concrete :
    (concreteBVLRA 60).toHybridFormula.projectedCount = pactThreshNat 1 ∧
    (9 / 10 : ℝ) <
      (dens {seed : IterSeed witnessWidth .shift (pactMaxDepth witnessWidth) |
        levelCellCard (concreteBVLRA 60).toHybridFormula seed 1 ⟨3, by decide⟩ < pactThreshNat 1 ∧
        fixLastHashLiteralShift (concreteBVLRAOracle 60 (by decide)) seed 1
          (levelCellCard (concreteBVLRA 60).toHybridFormula seed 1 ⟨3, by decide⟩)
          (pactThreshNat 1) = none} : ℝ) := by
  have hcnt : (concreteBVLRA 60).toHybridFormula.projectedCount = 61 :=
    concreteBVLRA_projectedCount (by decide)
  have hth : pactThreshNat 1 = 61 := pactThreshNat_one
  exact ⟨by omega,
    fixLastHashLiteralShift_fails_high_prob (concreteBVLRA 60).toHybridFormula
      (concreteBVLRAOracle 60 (by decide)) (one_le_pactMaxDepth witnessWidth) hcnt⟩

end ConcreteBVLRA

end Papers.arxiv_2507_18612
