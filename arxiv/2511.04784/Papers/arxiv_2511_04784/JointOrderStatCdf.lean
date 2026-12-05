module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04784.OrderStatistics
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Joint Cumulative Distribution Function of Order Statistics

This file formalizes the finite-sample joint cumulative distribution function of order statistics
for independent and identically distributed real random variables:

1. Multinomial count-index representation (`jointOrderStatCdfCountSet`, `jointOrderStatCdfSum`)
   and its equivalence with the iterated nested summation (`jointOrderStatNestedSum`) for any
   monotone rank selection.
2. Exact multinomial-sum formula for the joint cumulative probability
   `P.real {ω | ∀ j, X_{(r j)}(ω) ≤ x j}` when the threshold tuple `x` is monotone, valid for
   every Borel probability measure on `ℝ` (including laws with atoms).
3. Extension to arbitrary threshold tuples `x : Fin k → ℝ` under monotone rank selection `r` by
   replacing `x` with its running suffix minimum `suffixMin x`.
4. Explicit unit-uniform counterexamples (`n = 2, k = 2, r = id, x = ![4 / 5, 1 / 2]`) refuting
   both the zero-outside-strict-monotonicity clause and the ascending-sort substitution in the
   source statement.

## Main declarations

- `Papers.«arxiv-2511.04784».jointOrderStatCdfCountSet`,
  `Papers.«arxiv-2511.04784».jointOrderStatCdfSum`,
  `Papers.«arxiv-2511.04784».nestedUpperTailSum`,
  `Papers.«arxiv-2511.04784».jointOrderStatNestedSum`,
  `Papers.«arxiv-2511.04784».jointOrderStatCdfSum_eq_nestedSum`: multinomial antidiagonal and
  iterated nested-sum representations of the joint order-statistic cumulative distribution formula.
- `Papers.«arxiv-2511.04784».suffixMin`,
  `Papers.«arxiv-2511.04784».monotone_suffixMin`,
  `Papers.«arxiv-2511.04784».suffixMin_le`,
  `Papers.«arxiv-2511.04784».suffixMin_eq_of_monotone`: running suffix minimum of a finite real
  tuple.
- `Papers.«arxiv-2511.04784».measureReal_forall_orderStatistic_le_of_monotone`,
  `Papers.«arxiv-2511.04784».measureReal_forall_orderStatistic_le_eq_nestedSum_of_monotone`:
  joint cumulative distribution formula for monotone threshold tuples.
- `Papers.«arxiv-2511.04784».measureReal_forall_orderStatistic_le`,
  `Papers.«arxiv-2511.04784».measureReal_forall_orderStatistic_le_eq_nestedSum`: sharp joint
  cumulative distribution formula for arbitrary threshold tuples via `suffixMin`.
- `Papers.«arxiv-2511.04784».exists_orderStatistic_jointCdf_ne_zero_of_not_strictMono`,
  `Papers.«arxiv-2511.04784».exists_orderStatistic_jointCdf_ne_sort`: counterexamples on
  independent `Uniform(0, 1)` samples to the unmonotone clauses in the source statement and proof.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 2):
- `\label{thm: CDF_Ordered}`, `\eqref{eq: P0}` (Theorem 2.5, repaired via `suffixMin`):
  `jointOrderStatCdfCountSet`, `jointOrderStatCdfSum`, `jointOrderStatNestedSum`,
  `jointOrderStatCdfSum_eq_nestedSum`, `suffixMin`, `measureReal_forall_orderStatistic_le`,
  `measureReal_forall_orderStatistic_le_eq_nestedSum`.
- Corollary 2.6 (`x_1 ≤ ⋯ ≤ x_k`): `measureReal_forall_orderStatistic_le_of_monotone`,
  `measureReal_forall_orderStatistic_le_eq_nestedSum_of_monotone`.

## Formalization notes

In `Ptail.tex` (`arXiv:2511.04784`, Section 2, Theorem 2.5
`\label{thm: CDF_Ordered}`, lines 299–308, and Proof 1 `\eqref{eq: CDF_range}`, lines 391–404):
1. The theorem statement asserts that `F_{(r_1, ..., r_k)}^n(x_1, ..., x_k)` vanishes whenever
   `x_1 < x_2 < ⋯ < x_k` fails; however, a joint cumulative distribution function is nondecreasing
   in each coordinate and remains positive whenever all coordinates exceed a positive-mass support
   point (for example, `1 / 4 ≠ 0` at `x = (4 / 5, 1 / 2)` for two independent `Uniform(0, 1)`
   variables; see `exists_orderStatistic_jointCdf_ne_zero_of_not_strictMono`).
2. Equation `\eqref{eq: CDF_range}` in Proof 1 replaces an arbitrary tuple `(y_1, ..., y_k)` by its
   ascending rearrangement `(y_{(1)}^k, ..., y_{(k)}^k)`; for `(y_1, y_2) = (4 / 5, 1 / 2)` and two
   independent `Uniform(0, 1)` variables with `(r_1, r_2) = (1, 2)`, the joint cumulative
   probability is `1 / 4`, whereas evaluating the multinomial sum at `(y_{(1)}^2, y_{(2)}^2) =
   (1 / 2, 4 / 5)` yields `11 / 20 ≠ 1 / 4` (see `exists_orderStatistic_jointCdf_ne_sort`).
   Replacing `x` by its running suffix minimum `suffixMin x` (`x'_i = min_{j ≥ i} x_j`) gives the
   exact formula for all `x ∈ ℝ^k` (`measureReal_forall_orderStatistic_le`).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2511_04784

/-! ### Section 2.5a: Multinomial Count Set and Nested Summation -/

/-- Set of `(k + 1)`-cell count vectors `J : Fin (k + 1) → ℕ` summing to `n` whose upper-tail sums
satisfy `∑_{i > j} J_i ≤ n - 1 - r_j` for each `j : Fin k` (corresponding in 1-indexed rank
notation `r'_{j+1} = r_j + 1` to `∑_{i = j + 1}^k J_i ≤ n - r'_{j+1}`). -/
def jointOrderStatCdfCountSet (n k : ℕ) (r : Fin k → Fin n) : Finset (Fin (k + 1) → ℕ) :=
  (Finset.piAntidiag Finset.univ n).filter fun J ↦
    ∀ j : Fin k,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (j : ℕ) < (i : ℕ)), J i ≤
        n - 1 - (r j : ℕ)

/-- Unfolding identity for `jointOrderStatCdfCountSet`. -/
theorem jointOrderStatCdfCountSet_def (n k : ℕ) (r : Fin k → Fin n) :
    jointOrderStatCdfCountSet n k r =
      (Finset.piAntidiag Finset.univ n).filter fun J ↦
        ∀ j : Fin k,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (j : ℕ) < (i : ℕ)), J i ≤
            n - 1 - (r j : ℕ) :=
  (rfl)

@[simp, grind =]
theorem mem_jointOrderStatCdfCountSet_iff {n k : ℕ} {r : Fin k → Fin n}
    {J : Fin (k + 1) → ℕ} :
    J ∈ jointOrderStatCdfCountSet n k r ↔
      (∑ i : Fin (k + 1), J i = n) ∧
        ∀ j : Fin k,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (j : ℕ) < (i : ℕ)), J i ≤
            n - 1 - (r j : ℕ) := by
  simp [jointOrderStatCdfCountSet, Finset.mem_piAntidiag]

/-- Multinomial-sum expression for the joint cumulative distribution function of the order
statistics selected by `r : Fin k → Fin n`, evaluated at cumulative distribution function `F` and
threshold tuple `x : Fin k → ℝ`. -/
def jointOrderStatCdfSum {n k : ℕ} (r : Fin k → Fin n) (F : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ J ∈ jointOrderStatCdfCountSet n k r,
    ((n.factorial : ℝ) / ∏ i : Fin (k + 1), ((J i).factorial : ℝ)) *
      ∏ i : Fin (k + 1), jointOrderStatGap F x i ^ J i

/-- Unfolding identity for `jointOrderStatCdfSum`. -/
theorem jointOrderStatCdfSum_def {n k : ℕ} (r : Fin k → Fin n) (F : ℝ → ℝ) :
    jointOrderStatCdfSum r F = fun x ↦
      ∑ J ∈ jointOrderStatCdfCountSet n k r,
        ((n.factorial : ℝ) / ∏ i : Fin (k + 1), ((J i).factorial : ℝ)) *
          ∏ i : Fin (k + 1), jointOrderStatGap F x i ^ J i :=
  (rfl)

@[simp, grind =]
theorem jointOrderStatCdfSum_apply {n k : ℕ} (r : Fin k → Fin n) (F : ℝ → ℝ) (x : Fin k → ℝ) :
    jointOrderStatCdfSum r F x =
      ∑ J ∈ jointOrderStatCdfCountSet n k r,
        ((n.factorial : ℝ) / ∏ i : Fin (k + 1), ((J i).factorial : ℝ)) *
          ∏ i : Fin (k + 1), jointOrderStatGap F x i ^ J i :=
  (rfl)

/-- Recursive nested summation over `k`-tuples of natural numbers with cumulative upper-tail caps
`u : Fin k → ℕ`: at `k = 0` it evaluates `body Fin.elim0`, and at `k + 1` it sums the top count
`jLast ∈ [0, u (Fin.last k)]` and recurses with shifted caps `j ↦ u j.castSucc - jLast`. -/
def nestedUpperTailSum : {k : ℕ} → (Fin k → ℕ) → ((Fin k → ℕ) → ℝ) → ℝ
  | 0, _, body => body Fin.elim0
  | _ + 1, u, body =>
      ∑ jLast ∈ Finset.Iic (u (Fin.last _)),
        nestedUpperTailSum (fun j ↦ u j.castSucc - jLast)
          (fun jInit ↦ body (Fin.snoc jInit jLast))

@[simp, grind =]
theorem nestedUpperTailSum_zero (u : Fin 0 → ℕ) (body : (Fin 0 → ℕ) → ℝ) :
    nestedUpperTailSum u body = body Fin.elim0 :=
  (rfl)

@[simp, grind =]
theorem nestedUpperTailSum_succ {k : ℕ} (u : Fin (k + 1) → ℕ)
    (body : (Fin (k + 1) → ℕ) → ℝ) :
    nestedUpperTailSum u body =
      ∑ jLast ∈ Finset.Iic (u (Fin.last k)),
        nestedUpperTailSum (fun j ↦ u j.castSucc - jLast)
          (fun jInit ↦ body (Fin.snoc jInit jLast)) :=
  (rfl)

/-- Iterated nested-sum form of the joint order-statistic cumulative distribution formula: sums
`J_k` from `0` to `n - 1 - r_{k-1}`, `J_{k-1}` from `0` to `n - 1 - r_{k-2} - J_k`, ..., and `J_1`
from `0` to `n - 1 - r_0 - ∑_{i=2}^k J_i`, with `J_0 = n - ∑_{i=1}^k J_i`. -/
def jointOrderStatNestedSum {n k : ℕ} (r : Fin k → Fin n) (F : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  nestedUpperTailSum (fun j ↦ n - 1 - (r j : ℕ)) fun jPos ↦
    let J : Fin (k + 1) → ℕ := Fin.cons (n - ∑ j : Fin k, jPos j) jPos
    ((n.factorial : ℝ) / ∏ i : Fin (k + 1), ((J i).factorial : ℝ)) *
      ∏ i : Fin (k + 1), jointOrderStatGap F x i ^ J i

/-- Unfolding identity for `jointOrderStatNestedSum`. -/
theorem jointOrderStatNestedSum_def {n k : ℕ} (r : Fin k → Fin n) (F : ℝ → ℝ) :
    jointOrderStatNestedSum r F = fun x ↦
      nestedUpperTailSum (fun j ↦ n - 1 - (r j : ℕ)) fun jPos ↦
        let J : Fin (k + 1) → ℕ := Fin.cons (n - ∑ j : Fin k, jPos j) jPos
        ((n.factorial : ℝ) / ∏ i : Fin (k + 1), ((J i).factorial : ℝ)) *
          ∏ i : Fin (k + 1), jointOrderStatGap F x i ^ J i :=
  (rfl)

@[simp, grind =]
theorem jointOrderStatNestedSum_apply {n k : ℕ} (r : Fin k → Fin n) (F : ℝ → ℝ) (x : Fin k → ℝ) :
    jointOrderStatNestedSum r F x =
      nestedUpperTailSum (fun j ↦ n - 1 - (r j : ℕ)) fun jPos ↦
        let J : Fin (k + 1) → ℕ := Fin.cons (n - ∑ j : Fin k, jPos j) jPos
        ((n.factorial : ℝ) / ∏ i : Fin (k + 1), ((J i).factorial : ℝ)) *
          ∏ i : Fin (k + 1), jointOrderStatGap F x i ^ J i :=
  (rfl)

section NestedSumEquiv

private def upperTailFinset {k : ℕ} (u : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun i ↦ Finset.Iic (u i)).filter fun jPos ↦
    ∀ j : Fin k, ∑ i ∈ Finset.univ.filter (j ≤ ·), jPos i ≤ u j

private lemma mem_upperTailFinset_iff {k : ℕ} {u : Fin k → ℕ} {jPos : Fin k → ℕ} :
    jPos ∈ upperTailFinset u ↔
      ∀ j : Fin k, ∑ i ∈ Finset.univ.filter (j ≤ ·), jPos i ≤ u j := by
  simp only [upperTailFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro h i
  refine le_trans ?_ (h i)
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)

private lemma sum_filter_le_snoc {k : ℕ} (jInit : Fin k → ℕ) (jLast : ℕ) (j₀ : Fin k) :
    ∑ i ∈ Finset.univ.filter (j₀.castSucc ≤ ·), Fin.snoc jInit jLast i =
      (∑ i ∈ Finset.univ.filter (j₀ ≤ ·), jInit i) + jLast := by
  simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_le_castSucc_iff,
    Fin.snoc_castSucc, Fin.le_last, ↓reduceIte, Fin.snoc_last]

private lemma sum_filter_last_snoc {k : ℕ} (jInit : Fin k → ℕ) (jLast : ℕ) :
    ∑ i ∈ Finset.univ.filter (Fin.last k ≤ ·), Fin.snoc jInit jLast i = jLast := by
  have hflt : Finset.univ.filter (Fin.last k ≤ ·) = {Fin.last k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm (Fin.le_last i) h, fun h ↦ h ▸ le_rfl⟩
  rw [hflt, Finset.sum_singleton, Fin.snoc_last]

private lemma nestedUpperTailSum_eq_sum_upperTailFinset :
    ∀ {k : ℕ} {u : Fin k → ℕ}, Antitone u → ∀ (body : (Fin k → ℕ) → ℝ),
      nestedUpperTailSum u body = ∑ jPos ∈ upperTailFinset u, body jPos
  | 0, u, _, body => by
    rw [nestedUpperTailSum_zero]
    have huniv : upperTailFinset u = {Fin.elim0} := by
      ext f
      rw [mem_upperTailFinset_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim f Fin.elim0, fun _ j ↦ Fin.elim0 j⟩
    rw [huniv, Finset.sum_singleton]
  | k + 1, u, hu, body => by
    rw [nestedUpperTailSum_succ]
    have hstep : ∀ jLast ∈ Finset.Iic (u (Fin.last k)),
        nestedUpperTailSum (fun j ↦ u j.castSucc - jLast)
          (fun jInit ↦ body (Fin.snoc jInit jLast)) =
          ∑ jInit ∈ upperTailFinset (fun j ↦ u j.castSucc - jLast),
            body (Fin.snoc jInit jLast) := by
      intro jLast _
      apply nestedUpperTailSum_eq_sum_upperTailFinset
      intro i j hij
      exact Nat.sub_le_sub_right (hu (Fin.castSucc_le_castSucc_iff.mpr hij)) jLast
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨jLast, jInit⟩ hp
      rw [Finset.mem_sigma, Finset.mem_Iic, mem_upperTailFinset_iff] at hp
      rw [mem_upperTailFinset_iff]
      intro j
      induction j using Fin.lastCases with
      | last =>
        rw [sum_filter_last_snoc]
        exact hp.1
      | cast j₀ =>
        rw [sum_filter_le_snoc]
        have hcap : u (Fin.last k) ≤ u j₀.castSucc := hu (Fin.le_last j₀.castSucc)
        have hinit := hp.2 j₀
        have hjlast := hp.1
        omega
    · rintro ⟨jLast₁, jInit₁⟩ _ ⟨jLast₂, jInit₂⟩ _ heq
      have hlast : jLast₁ = jLast₂ := by
        simpa only [Fin.snoc_last] using congr_fun heq (Fin.last k)
      have hinit : jInit₁ = jInit₂ := by
        simpa only [Fin.init_snoc] using congr_arg Fin.init heq
      exact Sigma.ext hlast (heq_of_eq hinit)
    · intro jPos hjPos
      rw [mem_upperTailFinset_iff] at hjPos
      refine ⟨⟨jPos (Fin.last k), Fin.init jPos⟩, ?_, Fin.snoc_init_self jPos⟩
      rw [Finset.mem_sigma, Finset.mem_Iic, mem_upperTailFinset_iff]
      refine ⟨?_, ?_⟩
      · have hlast := hjPos (Fin.last k)
        rwa [← Fin.snoc_init_self jPos, sum_filter_last_snoc] at hlast
      · intro j₀
        have hcast := hjPos j₀.castSucc
        rw [← Fin.snoc_init_self jPos, sum_filter_le_snoc] at hcast
        dsimp only
        omega

private lemma sum_filter_lt_cons {k : ℕ} (a : ℕ) (jPos : Fin k → ℕ) (j : Fin k) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (j : ℕ) < (i : ℕ)),
      Fin.cons a jPos i = ∑ m ∈ Finset.univ.filter (j ≤ ·), jPos m := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
    Fin.cons_succ, Fin.val_succ, zero_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hiff : (j : ℕ) < (m : ℕ) + 1 ↔ j ≤ m := by
    rw [Fin.le_def]
    omega
  simp only [hiff]

/-- When the rank selection `r : Fin k → Fin n` is monotone, the multinomial antidiagonal sum
`jointOrderStatCdfSum r F x` coincides with the iterated nested sum `jointOrderStatNestedSum r F x`
for every `k` (including `k = 0`). -/
theorem jointOrderStatCdfSum_eq_nestedSum {n k : ℕ} {r : Fin k → Fin n} (hr : Monotone r)
    (F : ℝ → ℝ) (x : Fin k → ℝ) :
    jointOrderStatCdfSum r F x = jointOrderStatNestedSum r F x := by
  have hu : Antitone (fun j : Fin k ↦ n - 1 - (r j : ℕ)) := by
    intro i j hij
    have hrij : (r i : ℕ) ≤ (r j : ℕ) := Fin.le_def.mp (hr hij)
    dsimp only
    omega
  rw [jointOrderStatCdfSum_apply, jointOrderStatNestedSum_apply,
    nestedUpperTailSum_eq_sum_upperTailFinset hu]
  symm
  refine Finset.sum_bij (fun jPos _ ↦ Fin.cons (n - ∑ j : Fin k, jPos j) jPos) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro jPos hjPos
    rw [mem_upperTailFinset_iff] at hjPos
    have hsum_le : ∑ j : Fin k, jPos j ≤ n := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · let j₀ : Fin k := ⟨0, hk⟩
        have h0 := hjPos j₀
        have hflt : Finset.univ.filter (j₀ ≤ ·) = Finset.univ := by
          ext m
          simp [j₀, Fin.le_def]
        rw [hflt] at h0
        omega
    rw [mem_jointOrderStatCdfCountSet_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · rw [sum_filter_lt_cons]
      exact hjPos j
  · intro jPos₁ _ jPos₂ _ heq
    simpa only [Fin.tail_cons] using congr_arg Fin.tail heq
  · intro J hJ
    rw [mem_jointOrderStatCdfCountSet_iff] at hJ
    refine ⟨Fin.tail J, ?_, ?_⟩
    · rw [mem_upperTailFinset_iff]
      intro j
      have hj := hJ.2 j
      rwa [← Fin.cons_self_tail J, sum_filter_lt_cons] at hj
    · have hsum : J 0 + ∑ j : Fin k, Fin.tail J j = n := by
        simpa only [Fin.sum_univ_succ, Fin.tail] using hJ.1
      have hJ0 : n - ∑ j : Fin k, Fin.tail J j = J 0 := by omega
      rw [hJ0, Fin.cons_self_tail]

end NestedSumEquiv

/-! ### Section 2.5b: Running Suffix Minimum -/

/-- Running suffix minimum `x'_i = min_{j ≥ i} x_j` of a finite tuple `x : Fin k → ℝ`. -/
def suffixMin {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  Finset.inf' (Finset.univ.filter (i ≤ ·))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ x

/-- Unfolding identity for `suffixMin`. -/
theorem suffixMin_def {k : ℕ} (x : Fin k → ℝ) :
    suffixMin x = fun i : Fin k ↦
      Finset.inf' (Finset.univ.filter (i ≤ ·))
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ x :=
  (rfl)

@[simp, grind =]
theorem suffixMin_apply {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    suffixMin x i =
      Finset.inf' (Finset.univ.filter (i ≤ ·))
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ x :=
  (rfl)

/-- Characterization of lower bounds on `suffixMin x i` by lower bounds on all suffix entries
`x j` with `i ≤ j`. -/
theorem le_suffixMin_iff {k : ℕ} {x : Fin k → ℝ} {i : Fin k} {y : ℝ} :
    y ≤ suffixMin x i ↔ ∀ j : Fin k, i ≤ j → y ≤ x j := by
  rw [suffixMin_apply]
  exact ⟨fun h j hij ↦
      h.trans (Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)),
    fun h ↦ Finset.le_inf' _ _ fun j hj ↦ h j (Finset.mem_filter.mp hj).2⟩

/-- The running suffix minimum `suffixMin x` is monotone on `Fin k`. -/
theorem monotone_suffixMin {k : ℕ} (x : Fin k → ℝ) : Monotone (suffixMin x) := by
  intro i₁ i₂ hi
  rw [le_suffixMin_iff]
  intro j hij
  rw [suffixMin_apply]
  exact Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi.trans hij⟩)

/-- Each entry of `suffixMin x` is bounded above by the corresponding entry of `x`. -/
theorem suffixMin_le {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : suffixMin x i ≤ x i :=
  Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)

/-- When `x : Fin k → ℝ` is already monotone, `suffixMin x` equals `x`. -/
theorem suffixMin_eq_of_monotone {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) :
    suffixMin x = x := by
  ext i
  exact le_antisymm (suffixMin_le x i) (le_suffixMin_iff.mpr fun j hij ↦ hx hij)

/-- For a monotone rank selection `r : Fin k → Fin n`, bounding every selected order statistic
`orderStatistic (r j) s` by `x j` is equivalent to bounding it by `suffixMin x j`. -/
theorem forall_orderStatistic_le_iff_suffixMin {n k : ℕ} {r : Fin k → Fin n} (hr : Monotone r)
    (s : Fin n → ℝ) (x : Fin k → ℝ) :
    (∀ j : Fin k, orderStatistic (r j) s ≤ x j) ↔
      ∀ j : Fin k, orderStatistic (r j) s ≤ suffixMin x j := by
  refine ⟨fun h i ↦ le_suffixMin_iff.mpr fun j hij ↦ ?_,
    fun h j ↦ (h j).trans (suffixMin_le x j)⟩
  have hmono : orderStatistic (r i) s ≤ orderStatistic (r j) s := by
    rw [orderStatistic_def, orderStatistic_def]
    exact Tuple.monotone_sort s (hr hij)
  exact hmono.trans (h j)

/-! ### Section 2.6: Multinomial Law of Joint Order-Statistic Sublevel Events -/

section JointCdfProof

private def intervalIndex {k : ℕ} (x : Fin k → ℝ) (y : ℝ) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun j : Fin k ↦ x j < y).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩

private lemma intervalIndex_le_iff {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) (j : Fin k)
    (y : ℝ) :
    (intervalIndex x y : ℕ) ≤ (j : ℕ) ↔ y ≤ x j := by
  dsimp [intervalIndex]
  constructor
  · contrapose!
    intro hlt
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun m : Fin k ↦ x m < y) := by
      intro m hm
      rw [Finset.mem_Iic] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, (hx hm).trans_lt hlt⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hle
    have hsub : Finset.univ.filter (fun m : Fin k ↦ x m < y) ⊆ Finset.Iio j := by
      intro m hm
      have hlt : x m < x j := (Finset.mem_filter.mp hm).2.trans_le hle
      rw [Finset.mem_Iio]
      by_contra hge
      push Not at hge
      exact absurd (hx hge) (not_le.mpr hlt)
    have hcard := Finset.card_le_card hsub
    simpa only [Fin.card_Iio] using hcard

private lemma lt_intervalIndex_iff {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) (j : Fin k)
    (y : ℝ) :
    (j : ℕ) < (intervalIndex x y : ℕ) ↔ x j < y := by
  rw [← not_le, intervalIndex_le_iff hx, not_le]

private lemma intervalIndex_eq_iff {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) (i : Fin (k + 1))
    (y : ℝ) :
    intervalIndex x y = i ↔
      (∀ h : (i : ℕ) < k, y ≤ x ⟨i, h⟩) ∧
        (∀ h0 : (i : ℕ) ≠ 0, x ⟨(i : ℕ) - 1, by omega⟩ < y) := by
  rw [Fin.ext_iff]
  constructor
  · intro heq
    refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← intervalIndex_le_iff hx ⟨i, h⟩]
      exact heq.le
    · rw [← lt_intervalIndex_iff hx ⟨(i : ℕ) - 1, by omega⟩]
      simp only [heq]
      omega
  · rintro ⟨hup, hlow⟩
    apply le_antisymm
    · by_cases h : (i : ℕ) < k
      · exact (intervalIndex_le_iff hx ⟨i, h⟩ y).mpr (hup h)
      · have hi : (i : ℕ) = k := by omega
        have hlt := (intervalIndex x y).isLt
        omega
    · by_cases h0 : (i : ℕ) = 0
      · omega
      · have hgt := (lt_intervalIndex_iff hx ⟨(i : ℕ) - 1, by omega⟩ y).mpr (hlow h0)
        simp only at hgt
        omega

private lemma preimage_intervalIndex_singleton {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x)
    (i : Fin (k + 1)) :
    intervalIndex x ⁻¹' {i} =
      (if h : (i : ℕ) < k then Iic (x ⟨i, h⟩) else univ) ∩
        (if h0 : (i : ℕ) = 0 then univ else Ioi (x ⟨(i : ℕ) - 1, by omega⟩)) := by
  ext y
  rw [mem_preimage, mem_singleton_iff, intervalIndex_eq_iff hx, mem_inter_iff]
  refine and_congr ?_ ?_
  · by_cases h : (i : ℕ) < k
    · rw [dite_eq_left h, mem_Iic]
      exact ⟨fun hy ↦ hy h, fun hy _ ↦ hy⟩
    · rw [dite_eq_right h]
      simp [h]
  · by_cases h0 : (i : ℕ) = 0
    · rw [dite_eq_left h0]
      simp [h0]
    · rw [dite_eq_right h0, mem_Ioi]
      exact ⟨fun hy ↦ hy h0, fun hy _ ↦ hy⟩

private lemma measurable_intervalIndex {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) :
    Measurable (intervalIndex x) := by
  refine measurable_to_countable' fun i ↦ ?_
  rw [preimage_intervalIndex_singleton hx i]
  refine MeasurableSet.inter ?_ ?_
  · split_ifs
    · exact measurableSet_Iic
    · exact MeasurableSet.univ
  · split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Ioi

private lemma measureReal_preimage_intervalIndex {k : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {x : Fin k → ℝ} (hx : Monotone x) (i : Fin (k + 1)) :
    μ.real (intervalIndex x ⁻¹' {i}) = jointOrderStatGap (cdf μ) x i := by
  rw [preimage_intervalIndex_singleton hx i, jointOrderStatGap_apply]
  by_cases h : (i : ℕ) < k
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases h0 : (i : ℕ) = 0
    · rw [dite_eq_left h0, dite_eq_left h0, inter_univ, sub_zero, cdf_eq_real]
    · rw [dite_eq_right h0, dite_eq_right h0]
      have hset : Iic (x ⟨i, h⟩) ∩ Ioi (x ⟨(i : ℕ) - 1, by omega⟩) =
          Ioc (x ⟨(i : ℕ) - 1, by omega⟩) (x ⟨i, h⟩) := by
        ext y
        simp [mem_Ioc, and_comm]
      have hle : x ⟨(i : ℕ) - 1, by omega⟩ ≤ x ⟨i, h⟩ :=
        hx (Fin.le_def.mpr (Nat.sub_le _ _))
      rw [hset, μ.measureReal_Ioc_eq_cdf_sub hle]
  · rw [dite_eq_right h, dite_eq_right h]
    by_cases h0 : (i : ℕ) = 0
    · rw [dite_eq_left h0, dite_eq_left h0, univ_inter, probReal_univ, sub_zero]
    · rw [dite_eq_right h0, dite_eq_right h0, univ_inter, μ.measureReal_Ioi_eq_one_sub_cdf]

private lemma sum_jointOrderStatGap_eq_one {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : Fin k → ℝ} (hx : Monotone x) :
    ∑ i : Fin (k + 1), jointOrderStatGap (cdf μ) x i = 1 := by
  have hmeas := measurable_intervalIndex hx
  calc
    ∑ i : Fin (k + 1), jointOrderStatGap (cdf μ) x i
      = ∑ i : Fin (k + 1), (μ.map (intervalIndex x)).real {i} := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_measureReal_apply hmeas (measurableSet_singleton i),
          measureReal_preimage_intervalIndex μ hx i]
    _ = (μ.map (intervalIndex x)).real (Finset.univ : Finset (Fin (k + 1))) :=
        sum_measureReal_singleton (Finset.univ : Finset (Fin (k + 1)))
    _ = 1 := by simp

private lemma map_intervalIndex_eq_categoricalMeasure {k : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {x : Fin k → ℝ} (hx : Monotone x)
    (p : StdSimplex ℝ≥0 (Fin (k + 1)))
    (hp : ∀ i : Fin (k + 1), (p.weights i : ℝ) = jointOrderStatGap (cdf μ) x i) :
    μ.map (intervalIndex x) = categoricalMeasure p := by
  have hmeas := measurable_intervalIndex hx
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton i), categoricalMeasure_singleton]
  have hreal : (μ (intervalIndex x ⁻¹' {i})).toReal = (p.weights i : ℝ) := by
    rw [← measureReal_def, measureReal_preimage_intervalIndex μ hx i, hp i]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hreal, ENNReal.ofReal_coe_nnreal]

private lemma forall_orderStatistic_le_iff_mem_countSet {n k : ℕ} {x : Fin k → ℝ}
    (hx : Monotone x) (r : Fin k → Fin n) (s : Fin n → ℝ) :
    (∀ j : Fin k, orderStatistic (r j) s ≤ x j) ↔
      (fun i : Fin (k + 1) ↦
        (Finset.univ.filter fun m : Fin n ↦ intervalIndex x (s m) = i).card) ∈
          jointOrderStatCdfCountSet n k r := by
  let C : Fin (k + 1) → ℕ := fun i ↦
    (Finset.univ.filter fun m : Fin n ↦ intervalIndex x (s m) = i).card
  have hsum : ∑ i : Fin (k + 1), C i = n := by
    simpa only [C, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise
        (f := fun m : Fin n ↦ intervalIndex x (s m))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [mem_jointOrderStatCdfCountSet_iff, and_iff_right hsum]
  refine forall_congr' fun j ↦ ?_
  rw [orderStatistic_le_iff]
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i : Fin (k + 1) ↦ (j : ℕ) < (i : ℕ)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun m : Fin n ↦ s m ≤ x j)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hneg_eq : (Finset.univ.filter fun m : Fin n ↦ ¬ s m ≤ x j).card = ∑ i ∈ S, C i := by
    have hflt : (Finset.univ.filter fun m : Fin n ↦ ¬ s m ≤ x j) =
        Finset.univ.filter (fun m : Fin n ↦ intervalIndex x (s m) ∈ S) := by
      ext m
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
        lt_intervalIndex_iff hx j]
    rw [hflt]
    refine (Finset.card_eq_sum_card_fiberwise
      (f := fun m : Fin n ↦ intervalIndex x (s m))
      (s := Finset.univ.filter fun m : Fin n ↦ intervalIndex x (s m) ∈ S)
      (t := S) (fun _ hm ↦ (Finset.mem_filter.mp hm).2)).trans ?_
    refine Finset.sum_congr rfl fun i hi ↦ congr_arg Finset.card ?_
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hm
    rwa [hm]
  rw [hneg_eq] at hpart
  dsimp only [S, C] at hpart
  have hrj : (r j : ℕ) < n := (r j).isLt
  omega

/-- Joint cumulative distribution formula for monotone thresholds: for any Borel probability
measure `μ` on `ℝ` (atoms permitted), any rank selection `r : Fin k → Fin n`, any independent
`μ`-distributed sample `X : Fin n → Ω → ℝ`, and any monotone threshold tuple `x : Fin k → ℝ`,
`P.real {ω | ∀ j, orderStatistic (r j) (X · ω) ≤ x j}` equals
`jointOrderStatCdfSum r (cdf μ) x`. -/
theorem measureReal_forall_orderStatistic_le_of_monotone
    {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ} {r : Fin k → Fin n} {x : Fin k → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) (hx : Monotone x) :
    P.real {ω | ∀ j : Fin k, orderStatistic (r j) (fun m ↦ X m ω) ≤ x j} =
      jointOrderStatCdfSum r (cdf μ) x := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hgap_nn : ∀ i : Fin (k + 1), 0 ≤ jointOrderStatGap (cdf μ) x i := by
    intro i
    rw [← measureReal_preimage_intervalIndex μ hx i]
    exact measureReal_nonneg
  let w : Fin (k + 1) → ℝ≥0 := fun i ↦ ⟨jointOrderStatGap (cdf μ) x i, hgap_nn i⟩
  let p : StdSimplex ℝ≥0 (Fin (k + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm w
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        ext
        push_cast
        exact sum_jointOrderStatGap_eq_one μ hx }
  have hp_weights : ∀ i : Fin (k + 1), (p.weights i : ℝ) = jointOrderStatGap (cdf μ) x i := by
    intro i
    have hw : p.weights i = w i := congr_fun (Finsupp.coe_equivFunOnFinite_symm w) i
    rw [hw]
    rfl
  have hmeas_idx := measurable_intervalIndex hx
  let Y : Fin n → Ω → Fin (k + 1) := fun m ω ↦ intervalIndex x (X m ω)
  have hindep_Y : iIndepFun Y P := hindep.comp (fun _ ↦ intervalIndex x) (fun _ ↦ hmeas_idx)
  have hlaw_Y : ∀ m : Fin n, HasLaw (Y m) (categoricalMeasure p) P := by
    intro m
    rw [← map_intervalIndex_eq_categoricalMeasure μ hx p hp_weights]
    exact (hasLaw_map hmeas_idx.aemeasurable).comp (hlaw m)
  let C : Ω → Fin (k + 1) → ℕ :=
    fun ω i ↦ (Finset.univ.filter fun m : Fin n ↦ Y m ω = i).card
  have hmult : HasLaw C (multinomialMeasure n p) P := by
    simpa only [C, Finset.card_univ, Fintype.card_fin] using
      hindep_Y.hasLaw_card_filter_multinomialMeasure hlaw_Y Finset.univ
  have hevent : {ω | ∀ j : Fin k, orderStatistic (r j) (fun m ↦ X m ω) ≤ x j} =
      {ω | C ω ∈ (jointOrderStatCdfCountSet n k r : Set (Fin (k + 1) → ℕ))} := by
    ext ω
    exact forall_orderStatistic_le_iff_mem_countSet hx r (fun m ↦ X m ω)
  let _ : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  rw [hevent,
    hmult.measureReal_eq (p := fun z ↦ z ∈ (jointOrderStatCdfCountSet n k r : Set _))
      (jointOrderStatCdfCountSet n k r).measurableSet]
  change (multinomialMeasure n p).real (jointOrderStatCdfCountSet n k r : Set _) = _
  rw [← sum_measureReal_singleton (jointOrderStatCdfCountSet n k r), jointOrderStatCdfSum_apply]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJsum : ∑ i : Fin (k + 1), J i = n := (mem_jointOrderStatCdfCountSet_iff.mp hJ).1
  rw [multinomialMeasure_real_singleton, ite_eq_left hJsum]
  simp_rw [hp_weights]

/-- Iterated nested-sum version of `measureReal_forall_orderStatistic_le_of_monotone` when both
the rank selection `r` and the threshold tuple `x` are monotone. -/
theorem measureReal_forall_orderStatistic_le_eq_nestedSum_of_monotone
    {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ} {r : Fin k → Fin n} {x : Fin k → ℝ}
    (hr : Monotone r) (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (hx : Monotone x) :
    P.real {ω | ∀ j : Fin k, orderStatistic (r j) (fun m ↦ X m ω) ≤ x j} =
      jointOrderStatNestedSum r (cdf μ) x := by
  rw [measureReal_forall_orderStatistic_le_of_monotone hindep hlaw hx,
    jointOrderStatCdfSum_eq_nestedSum hr]

/-- Sharp joint cumulative distribution formula for arbitrary threshold tuples: for any Borel
probability measure `μ` on `ℝ` (atoms permitted), any monotone rank selection `r : Fin k → Fin n`,
any independent `μ`-distributed sample `X : Fin n → Ω → ℝ`, and any `x : Fin k → ℝ`,
`P.real {ω | ∀ j, orderStatistic (r j) (X · ω) ≤ x j}` equals
`jointOrderStatCdfSum r (cdf μ) (suffixMin x)`. -/
theorem measureReal_forall_orderStatistic_le
    {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ} {r : Fin k → Fin n}
    (hr : Monotone r) (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (x : Fin k → ℝ) :
    P.real {ω | ∀ j : Fin k, orderStatistic (r j) (fun m ↦ X m ω) ≤ x j} =
      jointOrderStatCdfSum r (cdf μ) (suffixMin x) := by
  have hset : {ω | ∀ j : Fin k, orderStatistic (r j) (fun m ↦ X m ω) ≤ x j} =
      {ω | ∀ j : Fin k, orderStatistic (r j) (fun m ↦ X m ω) ≤ suffixMin x j} := by
    ext ω
    exact forall_orderStatistic_le_iff_suffixMin hr (fun m ↦ X m ω) x
  rw [hset]
  exact measureReal_forall_orderStatistic_le_of_monotone hindep hlaw (monotone_suffixMin x)

/-- Iterated nested-sum version of `measureReal_forall_orderStatistic_le` for arbitrary threshold
tuples `x : Fin k → ℝ` under monotone rank selection `r`. -/
theorem measureReal_forall_orderStatistic_le_eq_nestedSum
    {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ} {r : Fin k → Fin n}
    (hr : Monotone r) (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (x : Fin k → ℝ) :
    P.real {ω | ∀ j : Fin k, orderStatistic (r j) (fun m ↦ X m ω) ≤ x j} =
      jointOrderStatNestedSum r (cdf μ) (suffixMin x) := by
  rw [measureReal_forall_orderStatistic_le hr hindep hlaw x,
    jointOrderStatCdfSum_eq_nestedSum hr]

end JointCdfProof

/-! ### Section 2.5c: Counterexamples to Unmonotone Clauses in the Source Formula -/

section Counterexamples

private lemma jointOrderStatCdfSum_two_id (F : ℝ → ℝ) (y : Fin 2 → ℝ) :
    jointOrderStatCdfSum (id : Fin 2 → Fin 2) F y =
      F (y 0) ^ 2 + 2 * F (y 0) * (F (y 1) - F (y 0)) := by
  rw [jointOrderStatCdfSum_eq_nestedSum strictMono_id.monotone, jointOrderStatNestedSum_apply,
    nestedUpperTailSum_succ]
  dsimp only [id_eq]
  have hcap2 : 2 - 1 - ((Fin.last 1 : Fin 2) : ℕ) = 0 := rfl
  have hIic0 : Finset.Iic (0 : ℕ) = {0} := by
    ext m
    simp
  rw [hcap2, hIic0, Finset.sum_singleton, nestedUpperTailSum_succ]
  have hcap1 : 2 - 1 - (((Fin.last 0 : Fin 1).castSucc : Fin 2) : ℕ) - 0 = 1 := rfl
  have hIic1 : Finset.Iic (1 : ℕ) = {0, 1} := by
    ext m
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hcap1, hIic1, Finset.sum_pair zero_ne_one, nestedUpperTailSum_zero, nestedUpperTailSum_zero]
  have hs00 : Fin.snoc (α := fun _ ↦ ℕ) (Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 0) 0 = ![0, 0] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [Fin.snoc]
  have hs10 : Fin.snoc (α := fun _ ↦ ℕ) (Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 1) 0 = ![1, 0] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [Fin.snoc]
  have hgap0 : jointOrderStatGap F y 0 = F (y 0) := by
    simp [jointOrderStatGap_apply]
  have hgap1 : jointOrderStatGap F y 1 = F (y 1) - F (y 0) := by
    simp [jointOrderStatGap_apply]
  rw [hs00, hs10]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three,
    hgap0, hgap1]
  have hv0 : ∀ a b c : ℕ, Fin.cons (α := fun _ ↦ ℕ) a ![b, c] 0 = a := fun _ _ _ ↦ rfl
  have hv1 : ∀ a b c : ℕ, Fin.cons (α := fun _ ↦ ℕ) a ![b, c] 1 = b := fun _ _ _ ↦ rfl
  have hv2 : ∀ a b c : ℕ, Fin.cons (α := fun _ ↦ ℕ) a ![b, c] 2 = c := fun _ _ _ ↦ rfl
  rw [hv0, hv1, hv2, hv0, hv1, hv2]
  norm_num
  ring

private lemma suffixMin_fourFifths_half :
    suffixMin ![(4 / 5 : ℝ), (1 / 2 : ℝ)] = ![(1 / 2 : ℝ), (1 / 2 : ℝ)] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · apply le_antisymm
    · rw [suffixMin_apply]
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Fin.zero_le 1⟩)
    · rw [le_suffixMin_iff, Fin.forall_fin_two]
      norm_num
  · apply le_antisymm
    · exact suffixMin_le _ 1
    · rw [le_suffixMin_iff, Fin.forall_fin_two]
      norm_num

private lemma orderStatistic_fourFifths_half :
    (fun j : Fin 2 ↦ orderStatistic j ![(4 / 5 : ℝ), (1 / 2 : ℝ)]) =
      ![(1 / 2 : ℝ), (4 / 5 : ℝ)] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [orderStatistic_zero]
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> norm_num
  · change orderStatistic (Fin.last 1) ![(4 / 5 : ℝ), (1 / 2 : ℝ)] = 4 / 5
    rw [orderStatistic_last]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> norm_num
    · exact Finset.le_sup' (fun i : Fin 2 ↦ ![(4 / 5 : ℝ), (1 / 2 : ℝ)] i)
        (Finset.mem_univ (0 : Fin 2))

private lemma cdf_uniformMeasure_half :
    cdf (uniformMeasure 0 1) (1 / 2) = 1 / 2 := by
  rw [cdf_uniformMeasure zero_lt_one]
  norm_num

private lemma cdf_uniformMeasure_fourFifths :
    cdf (uniformMeasure 0 1) (4 / 5) = 4 / 5 := by
  rw [cdf_uniformMeasure zero_lt_one]
  norm_num

private lemma not_strictMono_fourFifths_half :
    ¬ StrictMono ![(4 / 5 : ℝ), (1 / 2 : ℝ)] := by
  intro hs
  have hlt : (4 / 5 : ℝ) < 1 / 2 := hs Fin.zero_lt_one
  norm_num at hlt

private lemma uniformPDFReal_zero_one_nonneg (t : ℝ) : 0 ≤ uniformPDFReal 0 1 t := by
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · simp [uniformPDFReal_of_mem ht]
  · simp [uniformPDFReal_of_notMem ht]

private lemma uniformMeasure_zero_one_eq_withDensity_ofReal :
    uniformMeasure 0 1 = volume.withDensity (fun t ↦ ENNReal.ofReal (uniformPDFReal 0 1 t)) := by
  rw [uniformMeasure_eq_withDensity]
  congr 1
  ext t
  exact uniformPDF_eq_ofReal_uniformPDFReal t

private lemma measureReal_uniform_two_fourFifths_half :
    (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1).real
      {ω : Fin 2 → ℝ | ∀ j : Fin 2,
        orderStatistic j (fun m ↦ ω m) ≤ ![(4 / 5 : ℝ), (1 / 2 : ℝ)] j} = 1 / 4 := by
  have hindep : iIndepFun (fun (m : Fin 2) (ω : Fin 2 → ℝ) ↦ ω m)
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ uniformMeasure 0 1) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ m : Fin 2, HasLaw (fun ω : Fin 2 → ℝ ↦ ω m) (uniformMeasure 0 1)
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) :=
    fun m ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ uniformMeasure 0 1) m).hasLaw
  have h := measureReal_forall_orderStatistic_le (r := (id : Fin 2 → Fin 2))
    strictMono_id.monotone hindep hlaw ![(4 / 5 : ℝ), (1 / 2 : ℝ)]
  dsimp only [id_eq] at h
  rw [h, suffixMin_fourFifths_half, jointOrderStatCdfSum_two_id]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    cdf_uniformMeasure_half]
  norm_num

/-- For two independent `Uniform(0, 1)` random variables and the non-strictly-increasing threshold
pair `x = ![4 / 5, 1 / 2]`, the joint cumulative probability
`P.real {ω | X_{(0)}(ω) ≤ 4 / 5 ∧ X_{(1)}(ω) ≤ 1 / 2}` equals `1 / 4` (in particular, is nonzero),
refuting the claim that the joint cumulative distribution function vanishes outside
`{x | StrictMono x}`. -/
theorem exists_orderStatistic_jointCdf_ne_zero_of_not_strictMono :
    ∃ (P : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → ℝ) → ℝ) (f : ℝ → ℝ) (x : Fin 2 → ℝ),
      Measurable f ∧ (∀ t, 0 ≤ f t) ∧
      uniformMeasure 0 1 = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∧
      iIndepFun X P ∧
      (∀ m, HasLaw (X m) (uniformMeasure 0 1) P) ∧
      (∀ m, HasPDF (X m) P) ∧
      ¬ StrictMono x ∧
      P.real {ω | ∀ j : Fin 2, orderStatistic j (fun m ↦ X m ω) ≤ x j} = 1 / 4 ∧
      P.real {ω | ∀ j : Fin 2, orderStatistic j (fun m ↦ X m ω) ≤ x j} ≠ 0 := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun m ω ↦ ω m
  have hindep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ uniformMeasure 0 1) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ m : Fin 2, HasLaw (X m) (uniformMeasure 0 1) P :=
    fun m ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ uniformMeasure 0 1) m).hasLaw
  have hval : P.real {ω | ∀ j : Fin 2,
      orderStatistic j (fun m ↦ X m ω) ≤ ![(4 / 5 : ℝ), (1 / 2 : ℝ)] j} = 1 / 4 :=
    measureReal_uniform_two_fourFifths_half
  refine ⟨P, inferInstance, X, uniformPDFReal 0 1, ![(4 / 5 : ℝ), (1 / 2 : ℝ)],
    measurable_uniformPDFReal, uniformPDFReal_zero_one_nonneg,
    uniformMeasure_zero_one_eq_withDensity_ofReal, hindep, hlaw,
    fun m ↦ hasPDF_of_hasLaw_uniformMeasure (hlaw m), not_strictMono_fourFifths_half, hval, ?_⟩
  rw [hval]
  norm_num

/-- Evaluating `jointOrderStatCdfSum` at the ascending rearrangement `j ↦ orderStatistic j x` of
`x = ![4 / 5, 1 / 2]` for `Uniform(0, 1)` yields `11 / 20`, whereas the actual joint cumulative
probability `P.real {ω | ∀ j, orderStatistic j (X · ω) ≤ x j}` for two independent `Uniform(0, 1)`
random variables is `1 / 4 ≠ 11 / 20`. -/
theorem exists_orderStatistic_jointCdf_ne_sort :
    ∃ (P : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → ℝ) → ℝ) (f : ℝ → ℝ) (x : Fin 2 → ℝ),
      Measurable f ∧ (∀ t, 0 ≤ f t) ∧
      uniformMeasure 0 1 = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∧
      iIndepFun X P ∧
      (∀ m, HasLaw (X m) (uniformMeasure 0 1) P) ∧
      (∀ m, HasPDF (X m) P) ∧
      ¬ StrictMono x ∧
      P.real {ω | ∀ j : Fin 2, orderStatistic j (fun m ↦ X m ω) ≤ x j} = 1 / 4 ∧
      jointOrderStatCdfSum (id : Fin 2 → Fin 2) (cdf (uniformMeasure 0 1))
        (fun j ↦ orderStatistic j x) = 11 / 20 ∧
      P.real {ω | ∀ j : Fin 2, orderStatistic j (fun m ↦ X m ω) ≤ x j} ≠
        jointOrderStatCdfSum (id : Fin 2 → Fin 2) (cdf (uniformMeasure 0 1))
          (fun j ↦ orderStatistic j x) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun m ω ↦ ω m
  have hindep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ uniformMeasure 0 1) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ m : Fin 2, HasLaw (X m) (uniformMeasure 0 1) P :=
    fun m ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ uniformMeasure 0 1) m).hasLaw
  have hval : P.real {ω | ∀ j : Fin 2,
      orderStatistic j (fun m ↦ X m ω) ≤ ![(4 / 5 : ℝ), (1 / 2 : ℝ)] j} = 1 / 4 :=
    measureReal_uniform_two_fourFifths_half
  have hsort : jointOrderStatCdfSum (id : Fin 2 → Fin 2) (cdf (uniformMeasure 0 1))
      (fun j ↦ orderStatistic j ![(4 / 5 : ℝ), (1 / 2 : ℝ)]) = 11 / 20 := by
    rw [orderStatistic_fourFifths_half, jointOrderStatCdfSum_two_id]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      cdf_uniformMeasure_half, cdf_uniformMeasure_fourFifths]
    norm_num
  refine ⟨P, inferInstance, X, uniformPDFReal 0 1, ![(4 / 5 : ℝ), (1 / 2 : ℝ)],
    measurable_uniformPDFReal, uniformPDFReal_zero_one_nonneg,
    uniformMeasure_zero_one_eq_withDensity_ofReal, hindep, hlaw,
    fun m ↦ hasPDF_of_hasLaw_uniformMeasure (hlaw m), not_strictMono_fourFifths_half, hval,
    hsort, ?_⟩
  rw [hval, hsort]
  norm_num

end Counterexamples

end Papers.arxiv_2511_04784
