module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05613.AdaptivePrivacy
public import Papers.arxiv_2505_05613.TransportCalculus
public import Papers.arxiv_2505_05613.Concentration

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Differentially Private Bandit Algorithms, Privacy Guarantee, and Batch Invariants

Batch schedules and geometric batch sizes, behavioral `BanditPolicy` realizations of DP-KLUCB and
DP-IMED via cumulative Laplace noise without reward forgetting, pure $\epsilon$-global differential
privacy on $[0, 1]$ across View DP, Table DP, and adaptive continual release DP, and deterministic
reward-stack execution invariants for the batched regret decompositions of `arXiv:2505.05613v1`,
proved under standard Lean axioms.

## Main declarations
- Batch schedules: `cumBatch`, `geomCumPulls`, `geomBatchSize`, `cumBatch_geomBatchSize`,
  `geomBatchSize_pos`, `geomBatchSize_natCast`, `geomBatchSize_le_two_mul`,
  `tendsto_succ_div_geomCumPulls`, `tendsto_div_geomCumPulls`.
- Algorithms: `BatchState`, `batchStateBefore`, `isSelectionRound`, `algNoisySum`,
  `algPrivateMean`, `klucbArmScore`, `imedArmScore`, `batchedDetPolicy`, `dpKLUCBDet`, `dpIMEDDet`,
  `dpKLUCBPolicy`, `dpIMEDPolicy`.
- Privacy guarantees: `isViewDPOn_dpKLUCBPolicy`, `isTableDPOn_dpKLUCBPolicy`,
  `isAdaptiveContinualPureDPOn_dpKLUCBPolicy`, `isViewDPOn_dpIMEDPolicy`,
  `isTableDPOn_dpIMEDPolicy`, `isAdaptiveContinualPureDPOn_dpIMEDPolicy`.
- Reward-stack invariants: `FollowsBatchSchedule`, `stackEpochSum`, `stackEpochMean`,
  `algPrivateMean_runStack_eq_stackEpochMean`, `klucbScore_le_of_runStack_dpKLUCBDet`,
  `imedArmScore_le_of_runStack_dpIMEDDet`, `expectedPulls_dpKLUCBPolicy_eq`,
  `expectedPulls_dpIMEDPolicy_eq`.

## Source correspondence
- `sections/upper_bound.tex`, lines 58–138 (Algorithm 1): `BatchState`, `batchStateStep`,
  `batchStateBefore`, `isSelectionRound`,
  `algNoisySum`, `algPrivateMean`, `klucbArmScore`, `imedArmScore`, `finArgmin`, `finArgmax`,
  `klucbSelectArm`, `imedSelectArm`, `batchedDetPolicy`, `dpKLUCBDet`, `dpIMEDDet`,
  `dpKLUCBPolicy`, `dpIMEDPolicy`.
- `sections/upper_bound.tex`, lines 145–150 (Proposition 8) and
  `appendix/privacy_analysis.tex`, lines 57–103:
  `exists_noise_shift_batchedDetPolicy`, `isViewDPOn_ofRandomized_batchedDetPolicy`,
  `isViewDPOn_dpKLUCBPolicy`, `isTableDPOn_dpKLUCBPolicy`,
  `isAdaptiveContinualPureDPOn_dpKLUCBPolicy`, `isViewDPOn_dpIMEDPolicy`,
  `isTableDPOn_dpIMEDPolicy`, `isAdaptiveContinualPureDPOn_dpIMEDPolicy`.
- `sections/upper_bound.tex`, lines 170–180 and `appendix/ub_proof.tex`,
  lines 262–274: `cumBatch`, `geomCumPulls`, `geomBatchSize`,
  `geomBatchSize_zero`, `geomBatchSize_succ`, `geomBatchSize_pos`, `cumBatch_geomBatchSize`,
  `geomCumPulls_natCast`, `geomBatchSize_natCast`, `le_geomCumPulls`, `geomCumPulls_lt`,
  `geomCumPulls_le`, `geomBatchSize_le_add_one`, `geomBatchSize_le_two_mul`,
  `tendsto_succ_div_geomCumPulls`, `tendsto_div_geomCumPulls`.
- `appendix/ub_proof.tex`, lines 233–258, line 331, lines 496–507, and
  lines 654–801: `FollowsBatchSchedule`, `stackEpochSum`, `stackEpochMean`,
  `stackEpochMean_eq_fin_sum`, `algPrivateMean_runStack_eq_stackEpochMean`,
  `klucbScore_le_of_runStack_dpKLUCBDet`, `imedArmScore_le_of_runStack_dpIMEDDet`,
  `imedArmScore_le_log_of_runStack_dpIMEDDet`, `expectedPulls_dpKLUCBPolicy_eq`,
  `expectedPulls_dpIMEDPolicy_eq`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2505_05613
open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Batch Schedules and Geometric Batch Sizes -/

section BatchSchedules

/-- Cumulative pull count $n_m = \sum_{k=0}^m B_k$ after epoch $m$ under batch schedule $B$. -/
def cumBatch (B : ℕ → ℕ) (m : ℕ) : ℕ := ∑ k ∈ Finset.range (m + 1), B k
@[simp, grind =] theorem cumBatch_zero (B : ℕ → ℕ) : cumBatch B 0 = B 0 := by simp [cumBatch]
/-- Step recurrence `cumBatch B (m + 1) = cumBatch B m + B (m + 1)`. -/
theorem cumBatch_succ (B : ℕ → ℕ) (m : ℕ) : cumBatch B (m + 1) = cumBatch B m + B (m + 1) := by
  rw [cumBatch, Finset.sum_range_succ, cumBatch]
/-- Monotonicity of `m ↦ cumBatch B m` for every batch schedule `B : ℕ → ℕ`. -/
theorem monotone_cumBatch (B : ℕ → ℕ) : Monotone (cumBatch B) :=
  monotone_nat_of_le_succ fun m ↦ by rw [cumBatch_succ]; exact Nat.le_add_right _ _
/-- Lower bound `B 0 ≤ cumBatch B m` for all `m : ℕ`. -/
theorem le_cumBatch_zero (B : ℕ → ℕ) (m : ℕ) : B 0 ≤ cumBatch B m :=
  cumBatch_zero B ▸ monotone_cumBatch B (Nat.zero_le m)
/-- Positivity `0 < cumBatch B m` when all batch sizes are positive. -/
theorem cumBatch_pos {B : ℕ → ℕ} (hB : ∀ m, 0 < B m) (m : ℕ) : 0 < cumBatch B m :=
  lt_of_lt_of_le (hB 0) (le_cumBatch_zero B m)
/-- Strict monotonicity of `cumBatch B` when every batch size is positive. -/
theorem strictMono_cumBatch {B : ℕ → ℕ} (hB : ∀ m, 0 < B m) : StrictMono (cumBatch B) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [cumBatch_succ]; exact Nat.lt_add_of_pos_right (hB (m + 1))
/-- Linear lower bound `m + 1 ≤ cumBatch B m` when every batch size is positive. -/
theorem add_one_le_cumBatch {B : ℕ → ℕ} (hB : ∀ m, 0 < B m) (m : ℕ) : m + 1 ≤ cumBatch B m := by
  induction m with
  | zero => rw [cumBatch_zero]; exact hB 0
  | succ m ih => rw [cumBatch_succ]; have := hB (m + 1); omega
/-- Telescoping sum $\sum_{m=0}^{M-1} B_{m+1} = n_M - B_0$ of post-initial batch sizes. -/
theorem sum_range_batch_succ (B : ℕ → ℕ) (M : ℕ) :
    ∑ m ∈ Finset.range M, B (m + 1) = cumBatch B M - B 0 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, cumBatch_succ]; have := le_cumBatch_zero B M; omega

private noncomputable def geomRealSum (n₀ : ℕ) (α : ℝ) (m : ℕ) : ℝ :=
  (n₀ : ℝ) * (α ^ m - 1) / (α - 1)
private lemma geomRealSum_nonneg (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    0 ≤ geomRealSum n₀ α m :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg n₀) (sub_nonneg.mpr (one_le_pow₀ hα.le)))
    (sub_pos.mpr hα).le
private lemma geomRealSum_succ_sub (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    geomRealSum n₀ α (m + 1) - geomRealSum n₀ α m = (n₀ : ℝ) * α ^ m := by
  have hne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  dsimp only [geomRealSum]; field_simp [hne]; ring
private lemma geomRealSum_mono (n₀ : ℕ) {α : ℝ} (hα : 1 < α) {m : ℕ} :
    geomRealSum n₀ α m ≤ geomRealSum n₀ α (m + 1) := by
  have hnn : 0 ≤ (n₀ : ℝ) * α ^ m :=
    mul_nonneg (Nat.cast_nonneg n₀) (pow_nonneg (zero_lt_one.trans hα).le m)
  linarith [geomRealSum_succ_sub n₀ hα m]

/-- Geometric cumulative pull target $\lceil n_0 (\alpha^{m+1} - 1) / (\alpha - 1) \rceil$. -/
noncomputable def geomCumPulls (n₀ : ℕ) (α : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil ((n₀ : ℝ) * (α ^ (m + 1) - 1) / (α - 1))
/-- Geometric batch size $\lceil n_0 (\alpha^{m+1} - 1) / (\alpha - 1) \rceil -
\lceil n_0 (\alpha^m - 1) / (\alpha - 1) \rceil$. -/
noncomputable def geomBatchSize (n₀ : ℕ) (α : ℝ) (m : ℕ) : ℕ :=
  geomCumPulls n₀ α m - Nat.ceil ((n₀ : ℝ) * (α ^ m - 1) / (α - 1))
private lemma geomCumPulls_eq_ceil (n₀ : ℕ) (α : ℝ) (m : ℕ) :
    geomCumPulls n₀ α m = ⌈geomRealSum n₀ α (m + 1)⌉₊ := rfl
/-- Initial value `geomCumPulls n₀ α 0 = n₀` for `α ≠ 1`. -/
theorem geomCumPulls_zero (n₀ : ℕ) {α : ℝ} (hα : α ≠ 1) : geomCumPulls n₀ α 0 = n₀ := by
  rw [geomCumPulls, pow_one, mul_div_cancel_right₀ (n₀ : ℝ) (sub_ne_zero.mpr hα),
    Nat.ceil_natCast]
/-- Initial batch size `geomBatchSize n₀ α 0 = n₀` for `α ≠ 1`. -/
theorem geomBatchSize_zero (n₀ : ℕ) {α : ℝ} (hα : α ≠ 1) : geomBatchSize n₀ α 0 = n₀ := by
  simp [geomBatchSize, geomCumPulls_zero n₀ hα]
/-- Successor formula for `geomBatchSize n₀ α (m + 1)`. -/
theorem geomBatchSize_succ (n₀ : ℕ) (α : ℝ) (m : ℕ) :
    geomBatchSize n₀ α (m + 1) = geomCumPulls n₀ α (m + 1) - geomCumPulls n₀ α m := rfl
/-- Lower bound `(n₀ : ℝ) * (α ^ (m + 1) - 1) / (α - 1) ≤ (geomCumPulls n₀ α m : ℝ)`. -/
theorem le_geomCumPulls (n₀ : ℕ) (α : ℝ) (m : ℕ) :
    (n₀ : ℝ) * (α ^ (m + 1) - 1) / (α - 1) ≤ (geomCumPulls n₀ α m : ℝ) := Nat.le_ceil _
/-- Strict ceiling upper bound on `(geomCumPulls n₀ α m : ℝ)`. -/
theorem geomCumPulls_lt (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    (geomCumPulls n₀ α m : ℝ) < (n₀ : ℝ) * (α ^ (m + 1) - 1) / (α - 1) + 1 :=
  Nat.ceil_lt_add_one (geomRealSum_nonneg n₀ hα (m + 1))
/-- Ceiling upper bound on `(geomCumPulls n₀ α m : ℝ)`. -/
theorem geomCumPulls_le (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    (geomCumPulls n₀ α m : ℝ) ≤ (n₀ : ℝ) * (α ^ (m + 1) - 1) / (α - 1) + 1 :=
  (geomCumPulls_lt n₀ hα m).le
/-- Monotonicity of `m ↦ geomCumPulls n₀ α m` for `1 < α`. -/
theorem monotone_geomCumPulls (n₀ : ℕ) {α : ℝ} (hα : 1 < α) : Monotone (geomCumPulls n₀ α) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.ceil_mono (geomRealSum_mono n₀ hα)
/-- Telescoping identity `cumBatch (geomBatchSize n₀ α) m = geomCumPulls n₀ α m` for `1 < α`. -/
theorem cumBatch_geomBatchSize (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    cumBatch (geomBatchSize n₀ α) m = geomCumPulls n₀ α m := by
  induction m with
  | zero => simp [geomBatchSize]
  | succ m ih =>
    rw [cumBatch_succ, ih, geomBatchSize_succ]
    have hle : geomCumPulls n₀ α m ≤ geomCumPulls n₀ α (m + 1) :=
      monotone_geomCumPulls n₀ hα (Nat.le_succ m)
    omega
/-- Strict positivity `0 < geomBatchSize n₀ α m` for `0 < n₀` and `1 < α`. -/
theorem geomBatchSize_pos {n₀ : ℕ} {α : ℝ} (hn₀ : 0 < n₀) (hα : 1 < α) (m : ℕ) :
    0 < geomBatchSize n₀ α m := by
  have hn₀_ge : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  have hstep : geomRealSum n₀ α m + 1 ≤ geomRealSum n₀ α (m + 1) := by
    nlinarith [one_le_pow₀ hα.le (n := m), geomRealSum_succ_sub n₀ hα m]
  have hceil : ⌈geomRealSum n₀ α m⌉₊ + 1 ≤ ⌈geomRealSum n₀ α (m + 1)⌉₊ := by
    rw [← Nat.ceil_add_one (geomRealSum_nonneg n₀ hα m)]; exact Nat.ceil_mono hstep
  change 0 < ⌈geomRealSum n₀ α (m + 1)⌉₊ - ⌈geomRealSum n₀ α m⌉₊; omega
/-- Positivity `0 < geomCumPulls n₀ α m` for `0 < n₀` and `1 < α`. -/
theorem geomCumPulls_pos {n₀ : ℕ} {α : ℝ} (hn₀ : 0 < n₀) (hα : 1 < α) (m : ℕ) :
    0 < geomCumPulls n₀ α m :=
  cumBatch_geomBatchSize n₀ hα m ▸ cumBatch_pos (geomBatchSize_pos hn₀ hα) m
/-- Strict monotonicity of `geomCumPulls n₀ α` for `0 < n₀` and `1 < α`. -/
theorem strictMono_geomCumPulls {n₀ : ℕ} {α : ℝ} (hn₀ : 0 < n₀) (hα : 1 < α) :
    StrictMono (geomCumPulls n₀ α) := by
  rw [show geomCumPulls n₀ α = cumBatch (geomBatchSize n₀ α) from
    funext fun m ↦ (cumBatch_geomBatchSize n₀ hα m).symm]
  exact strictMono_cumBatch (geomBatchSize_pos hn₀ hα)

private lemma geomRealSum_natCast (n₀ : ℕ) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    geomRealSum n₀ (k : ℝ) m = ((n₀ * ∑ j ∈ Finset.range m, k ^ j : ℕ) : ℝ) := by
  have hk1 : (k : ℝ) ≠ 1 := by exact_mod_cast (by omega : k ≠ 1)
  dsimp only [geomRealSum]; rw [mul_div_assoc, ← geom_sum_eq hk1 m]; push_cast; rfl
/-- Exact cumulative pull count `geomCumPulls n₀ (k : ℝ) m = n₀ * ∑ j < m + 1, k ^ j` (`2 ≤ k`). -/
theorem geomCumPulls_natCast (n₀ : ℕ) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    geomCumPulls n₀ (k : ℝ) m = n₀ * ∑ j ∈ Finset.range (m + 1), k ^ j := by
  rw [geomCumPulls_eq_ceil, geomRealSum_natCast n₀ hk (m + 1), Nat.ceil_natCast]
/-- Exact geometric batch size `geomBatchSize n₀ (k : ℝ) m = n₀ * k ^ m` for integer `2 ≤ k`. -/
theorem geomBatchSize_natCast (n₀ : ℕ) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    geomBatchSize n₀ (k : ℝ) m = n₀ * k ^ m := by
  change ⌈geomRealSum n₀ (k : ℝ) (m + 1)⌉₊ - ⌈geomRealSum n₀ (k : ℝ) m⌉₊ = n₀ * k ^ m
  rw [geomRealSum_natCast n₀ hk (m + 1), geomRealSum_natCast n₀ hk m, Nat.ceil_natCast,
    Nat.ceil_natCast, Finset.sum_range_succ, mul_add, Nat.add_sub_cancel_left]
/-- Strict upper bound `(geomBatchSize n₀ α m : ℝ) < (n₀ : ℝ) * α ^ m + 1` for `1 < α`. -/
theorem geomBatchSize_lt_add_one (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    (geomBatchSize n₀ α m : ℝ) < (n₀ : ℝ) * α ^ m + 1 := by
  have hle : ⌈geomRealSum n₀ α m⌉₊ ≤ ⌈geomRealSum n₀ α (m + 1)⌉₊ :=
    Nat.ceil_mono (geomRealSum_mono n₀ hα)
  change ((⌈geomRealSum n₀ α (m + 1)⌉₊ - ⌈geomRealSum n₀ α m⌉₊ : ℕ) : ℝ) < _
  rw [Nat.cast_sub hle]
  linarith [Nat.ceil_lt_add_one (geomRealSum_nonneg n₀ hα (m + 1)),
    Nat.le_ceil (geomRealSum n₀ α m), geomRealSum_succ_sub n₀ hα m]
/-- Upper bound `(geomBatchSize n₀ α m : ℝ) ≤ (n₀ : ℝ) * α ^ m + 1` for `1 < α`. -/
theorem geomBatchSize_le_add_one (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    (geomBatchSize n₀ α m : ℝ) ≤ (n₀ : ℝ) * α ^ m + 1 :=
  (geomBatchSize_lt_add_one n₀ hα m).le
/-- Multiplicative batch bound `(geomBatchSize n₀ α m : ℝ) ≤ 2 * (n₀ : ℝ) * α ^ m` (`0 < n₀`). -/
theorem geomBatchSize_le_two_mul {n₀ : ℕ} {α : ℝ} (hn₀ : 0 < n₀) (hα : 1 < α) (m : ℕ) :
    (geomBatchSize n₀ α m : ℝ) ≤ 2 * (n₀ : ℝ) * α ^ m := by
  have hn₀_ge : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  have h1 : (1 : ℝ) ≤ (n₀ : ℝ) * α ^ m := by nlinarith [one_le_pow₀ hα.le (n := m)]
  linarith [geomBatchSize_le_add_one n₀ hα m]
/-- One-step affine bound `(geomCumPulls n₀ α (m + 1) : ℝ) < α * geomCumPulls n₀ α m + n₀ + 1`. -/
theorem geomCumPulls_succ_lt (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    (geomCumPulls n₀ α (m + 1) : ℝ) < α * (geomCumPulls n₀ α m : ℝ) + (n₀ : ℝ) + 1 := by
  have hne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hrec : geomRealSum n₀ α (m + 2) = α * geomRealSum n₀ α (m + 1) + (n₀ : ℝ) := by
    dsimp only [geomRealSum]; field_simp [hne]; ring
  have hlt := Nat.ceil_lt_add_one (geomRealSum_nonneg n₀ hα (m + 2))
  have hle : α * geomRealSum n₀ α (m + 1) ≤ α * (geomCumPulls n₀ α m : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil (geomRealSum n₀ α (m + 1))) (zero_lt_one.trans hα).le
  change (⌈geomRealSum n₀ α (m + 2)⌉₊ : ℝ) < _; linarith
/-- Exponential lower bound `(n₀ : ℝ) * α ^ m ≤ (geomCumPulls n₀ α m : ℝ)` for `1 < α`. -/
theorem mul_pow_le_geomCumPulls (n₀ : ℕ) {α : ℝ} (hα : 1 < α) (m : ℕ) :
    (n₀ : ℝ) * α ^ m ≤ (geomCumPulls n₀ α m : ℝ) := by
  have h1 : (n₀ : ℝ) * α ^ m ≤ geomRealSum n₀ α (m + 1) := by
    linarith [geomRealSum_succ_sub n₀ hα m, geomRealSum_nonneg n₀ hα m]
  exact h1.trans (Nat.le_ceil _)
/-- Vanishing epoch-to-pull ratio `((m + 1 : ℕ) : ℝ) / (geomCumPulls n₀ α m : ℝ) → 0`. -/
theorem tendsto_succ_div_geomCumPulls {n₀ : ℕ} {α : ℝ} (hn₀ : 0 < n₀) (hα : 1 < α) :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (geomCumPulls n₀ α m : ℝ)) atTop (𝓝 0) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hn₀_ge : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  have hbase := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hα).comp
    (tendsto_add_atTop_nat 1)).const_mul α
  rw [mul_zero] at hbase
  have hub : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / α ^ m) atTop (𝓝 0) :=
    hbase.congr fun m ↦ by
      dsimp only [Function.comp_def]; rw [pow_one, pow_succ']; field_simp [hα_pos.ne']
  refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) hub
  have hge : α ^ m ≤ (geomCumPulls n₀ α m : ℝ) := by nlinarith [mul_pow_le_geomCumPulls n₀ hα m]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hα_pos m) hge
/-- Vanishing ratio `(m : ℝ) / (geomCumPulls n₀ α m : ℝ) → 0` for `0 < n₀` and `1 < α`. -/
theorem tendsto_div_geomCumPulls {n₀ : ℕ} {α : ℝ} (hn₀ : 0 < n₀) (hα : 1 < α) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) / (geomCumPulls n₀ α m : ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ by positivity)
    (fun m ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) (Nat.cast_nonneg _))
    (tendsto_succ_div_geomCumPulls hn₀ hα)

end BatchSchedules

/-! ### 2. Deterministic Batch State Machine and Trajectory Invariants -/

section BatchStateMachine
variable {K T : ℕ}

/-- Tracker state for batched bandit execution over $K$ arms. -/
structure BatchState (K : ℕ) where
  /-- Number of completed post-initial batches $m_i$ for each arm $i \in \mathrm{Fin}\,K$. -/
  epoch : Fin K → ℕ
  /-- Number of remaining continuation pulls in the active batch (`0` at selection rounds). -/
  rem : ℕ
  /-- Arm currently being pulled during an active multi-round batch. -/
  curArm : Fin K

/-- Single-round state transition after playing `act` from batch state `st` under schedule `B`. -/
def batchStateStep (B : ℕ → ℕ) (st : BatchState K) (act : Fin K) : BatchState K :=
  if st.rem = 0 then
    if B (st.epoch act + 1) ≤ 1 then
      { epoch := Function.update st.epoch act (st.epoch act + 1), rem := 0, curArm := act }
    else { epoch := st.epoch, rem := B (st.epoch act + 1) - 1, curArm := act }
  else if st.rem = 1 then
    { epoch := Function.update st.epoch st.curArm (st.epoch st.curArm + 1)
      rem := 0, curArm := st.curArm }
  else { epoch := st.epoch, rem := st.rem - 1, curArm := st.curArm }

private lemma batchStateStep_of_rem_zero_le (B : ℕ → ℕ) {st : BatchState K} (h0 : st.rem = 0)
    (act : Fin K) (hlen : B (st.epoch act + 1) ≤ 1) : batchStateStep B st act =
      { epoch := Function.update st.epoch act (st.epoch act + 1), rem := 0, curArm := act } := by
  simp [batchStateStep, h0, hlen]
private lemma batchStateStep_of_rem_zero_gt (B : ℕ → ℕ) {st : BatchState K} (h0 : st.rem = 0)
    (act : Fin K) (hlen : ¬ B (st.epoch act + 1) ≤ 1) : batchStateStep B st act =
      { epoch := st.epoch, rem := B (st.epoch act + 1) - 1, curArm := act } := by
  simp [batchStateStep, h0, hlen]
private lemma batchStateStep_of_rem_one (B : ℕ → ℕ) {st : BatchState K} (h1 : st.rem = 1)
    (act : Fin K) : batchStateStep B st act =
      { epoch := Function.update st.epoch st.curArm (st.epoch st.curArm + 1)
        rem := 0, curArm := st.curArm } := by
  simp [batchStateStep, h1]
private lemma batchStateStep_of_rem_gt_one (B : ℕ → ℕ) {st : BatchState K} (h0 : st.rem ≠ 0)
    (h1 : st.rem ≠ 1) (act : Fin K) : batchStateStep B st act =
      { epoch := st.epoch, rem := st.rem - 1, curArm := st.curArm } := by
  simp [batchStateStep, h0, h1]

/-- Batch tracker state immediately before round index $t \in \mathbb{N}$ along trajectory $a$. -/
def batchStateBefore [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) : ℕ → BatchState K
  | 0 => { epoch := fun _ ↦ 0, rem := 0, curArm := 0 }
  | s + 1 =>
    let st := batchStateBefore B a s
    if hs : K * B 0 ≤ s ∧ s < T then batchStateStep B st (a ⟨s, hs.2⟩) else st
@[simp] theorem batchStateBefore_zero [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) :
    batchStateBefore B a 0 = { epoch := fun _ ↦ 0, rem := 0, curArm := 0 } := rfl
/-- On `t ≤ K * B 0`, `batchStateBefore B a t` stays at `{ epoch := 0, rem := 0, curArm := 0 }`. -/
theorem batchStateBefore_of_le_mul [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) {t : ℕ}
    (ht : t ≤ K * B 0) :
    batchStateBefore B a t = { epoch := fun _ ↦ 0, rem := 0, curArm := 0 } := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hnot : ¬ (K * B 0 ≤ s ∧ s < T) := fun h ↦ by omega
    simp [batchStateBefore, hnot, ih (Nat.le_of_succ_le ht)]
/-- Transition equation for `batchStateBefore` at rounds `K * B 0 ≤ s < T`. -/
theorem batchStateBefore_succ_of_ge [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) {s : ℕ}
    (hs₀ : K * B 0 ≤ s) (hsT : s < T) :
    batchStateBefore B a (s + 1) = batchStateStep B (batchStateBefore B a s) (a ⟨s, hsT⟩) := by
  have hcond : K * B 0 ≤ s ∧ s < T := ⟨hs₀, hsT⟩
  simp [batchStateBefore, hcond]
/-- Strict-prefix locality: `batchStateBefore B a t` depends only on `a s` for `s.1 < t`. -/
theorem batchStateBefore_congr [NeZero K] (B : ℕ → ℕ) {a a' : Fin T → Fin K} {t : ℕ}
    (h : ∀ s : Fin T, s.1 < t → a s = a' s) :
    batchStateBefore B a t = batchStateBefore B a' t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have ihs := ih fun u hu ↦ h u (Nat.lt_succ_of_lt hu)
    dsimp only [batchStateBefore]
    split_ifs with hs <;> [rw [ihs, h ⟨s, hs.2⟩ (Nat.lt_succ_self s)]; exact ihs]

private lemma le_epoch_batchStateStep (B : ℕ → ℕ) (st : BatchState K) (act i : Fin K) :
    st.epoch i ≤ (batchStateStep B st act).epoch i := by
  by_cases h0 : st.rem = 0
  · by_cases hlen : B (st.epoch act + 1) ≤ 1
    · rw [batchStateStep_of_rem_zero_le B h0 act hlen]
      by_cases hi : i = act <;> [subst hi; skip] <;> simp [Function.update, *]
    · rw [batchStateStep_of_rem_zero_gt B h0 act hlen]
  · by_cases h1 : st.rem = 1
    · rw [batchStateStep_of_rem_one B h1 act]
      by_cases hi : i = st.curArm <;> [subst hi; skip] <;> simp [Function.update, *]
    · rw [batchStateStep_of_rem_gt_one B h0 h1 act]

/-- Monotonicity of `t ↦ (batchStateBefore B a t).epoch i` along every trajectory `a`. -/
theorem monotone_epoch_batchStateBefore [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) (i : Fin K) :
    Monotone (fun t : ℕ ↦ (batchStateBefore B a t).epoch i) :=
  monotone_nat_of_le_succ fun _ ↦ by
    dsimp only [batchStateBefore]
    split_ifs <;> [exact le_epoch_batchStateStep B _ _ i; exact le_rfl]

/-- Predicate identifying post-exploration arm-selection rounds (`K * B 0 ≤ t.1` and `rem = 0`). -/
def isSelectionRound [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) (t : Fin T) : Prop :=
  K * B 0 ≤ t.1 ∧ (batchStateBefore B a t.1).rem = 0
instance instDecidableIsSelectionRound [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) (t : Fin T) :
    Decidable (isSelectionRound B a t) := inferInstanceAs (Decidable (_ ∧ _))
/-- Strict-prefix invariance of `isSelectionRound`. -/
theorem isSelectionRound_congr [NeZero K] (B : ℕ → ℕ) {a a' : Fin T → Fin K} {t : Fin T}
    (h : ∀ s : Fin T, s < t → a s = a' s) :
    isSelectionRound B a t ↔ isSelectionRound B a' t := by
  simp only [isSelectionRound, batchStateBefore_congr B (t := t.1) h]

/-- Quotient bound `s / b < K` whenever `s < K * b`. -/
theorem div_lt_of_lt_mul_right {s K b : ℕ} (h : s < K * b) : s / b < K := by
  by_contra hge
  exact Nat.not_le_of_gt h
    ((Nat.mul_le_mul_right b (Nat.not_lt.mp hge)).trans (Nat.div_mul_le_self s b))

private lemma div_eq_iff_bounds {s b j : ℕ} (hb : 0 < b) :
    s / b = j ↔ j * b ≤ s ∧ s < (j + 1) * b := by
  have hdiv := Nat.div_add_mod s b; have hmod := Nat.mod_lt s hb
  refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨Nat.div_mul_le_self s b, ?_⟩
    rw [Nat.add_mul, one_mul]; have := Nat.mul_comm (s / b) b; omega
  · rcases lt_trichotomy (s / b) j with hlt | rfl | hgt
    · have hle : s / b + 1 ≤ j := by omega
      have h1 := Nat.mul_le_mul_right b hle
      rw [Nat.add_mul, one_mul, Nat.mul_comm (s / b) b] at h1; omega
    · rfl
    · have hle : j + 1 ≤ s / b := by omega
      have h1 := Nat.mul_le_mul_right b hle
      rw [Nat.mul_comm (s / b) b] at h1; omega

/-- Trajectory compatibility predicate stating that `a` executes deterministic arm-by-arm initial
exploration on `s < K * B 0` and continues `curArm` whenever `rem ≠ 0`. -/
def FollowsBatchSchedule [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) : Prop :=
  (∀ (s : Fin T) (hs : s.1 < K * B 0), a s = ⟨s.1 / B 0, div_lt_of_lt_mul_right hs⟩) ∧
    ∀ s : Fin T, K * B 0 ≤ s.1 → (batchStateBefore B a s.1).rem ≠ 0 →
      a s = (batchStateBefore B a s.1).curArm

private def activeEpoch (st : BatchState K) (i : Fin K) : ℕ :=
  if st.rem ≠ 0 ∧ st.curArm = i then st.epoch i + 1 else st.epoch i
private lemma activeEpoch_of_rem_zero {st : BatchState K} (h : st.rem = 0) (i : Fin K) :
    activeEpoch st i = st.epoch i := by simp [activeEpoch, h]
private lemma activeEpoch_step_of_rem_zero (B : ℕ → ℕ) {st : BatchState K} (hrem : st.rem = 0)
    (act i : Fin K) : activeEpoch (batchStateStep B st act) i =
      if act = i then st.epoch i + 1 else st.epoch i := by
  by_cases hlen : B (st.epoch act + 1) ≤ 1
  · rw [batchStateStep_of_rem_zero_le B hrem act hlen]
    by_cases hi : act = i
    · subst hi; simp [activeEpoch]
    · have hne : i ≠ act := Ne.symm hi; simp [activeEpoch, Function.update, hi, hne]
  · rw [batchStateStep_of_rem_zero_gt B hrem act hlen]
    have hpos : B (st.epoch act + 1) - 1 ≠ 0 := by omega
    by_cases hi : act = i
    · subst hi; simp [activeEpoch, hpos]
    · simp [activeEpoch, hi]
private lemma activeEpoch_step_of_rem_ne_zero (B : ℕ → ℕ) {st : BatchState K} (hrem : st.rem ≠ 0)
    (act i : Fin K) : activeEpoch (batchStateStep B st act) i = activeEpoch st i := by
  by_cases h1 : st.rem = 1
  · rw [batchStateStep_of_rem_one B h1 act]
    by_cases hi : st.curArm = i
    · subst hi; simp [activeEpoch, hrem]
    · have hne : i ≠ st.curArm := Ne.symm hi; simp [activeEpoch, hrem, Function.update, hi, hne]
  · rw [batchStateStep_of_rem_gt_one B hrem h1 act]
    have hpos : st.rem - 1 ≠ 0 := by omega
    by_cases hi : st.curArm = i
    · subst hi; simp [activeEpoch, hrem, hpos]
    · simp [activeEpoch, hi]
private lemma monotone_activeEpoch [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) (i : Fin K) :
    Monotone (fun t : ℕ ↦ activeEpoch (batchStateBefore B a t) i) :=
  monotone_nat_of_le_succ fun s ↦ by
    dsimp only [batchStateBefore]
    split_ifs with hs
    · by_cases hrem : (batchStateBefore B a s).rem = 0
      · rw [activeEpoch_step_of_rem_zero B hrem, activeEpoch_of_rem_zero hrem]
        split_ifs <;> omega
      · rw [activeEpoch_step_of_rem_ne_zero B hrem]
    · exact le_rfl

private lemma filter_lt_succ_eq {P : Fin T → Prop} [DecidablePred P] {s : ℕ} (hs : s < T) :
    Finset.univ.filter (fun u : Fin T ↦ u.1 < s + 1 ∧ P u) =
      if P ⟨s, hs⟩ then insert ⟨s, hs⟩ (Finset.univ.filter fun u : Fin T ↦ u.1 < s ∧ P u)
      else Finset.univ.filter (fun u : Fin T ↦ u.1 < s ∧ P u) := by
  ext u; split_ifs with hPs <;>
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  · exact ⟨fun ⟨hu, hPu⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hu).elim (fun h ↦ Or.inr ⟨h, hPu⟩)
      (fun h ↦ Or.inl (Fin.ext h)), fun h ↦ h.elim (fun hEq ↦ hEq ▸ ⟨Nat.lt_succ_self s, hPs⟩)
      fun ⟨hlt, hPu⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hPu⟩⟩
  · refine ⟨fun ⟨hu, hPu⟩ ↦ ⟨?_, hPu⟩, fun ⟨hu, hPu⟩ ↦ ⟨Nat.lt_succ_of_lt hu, hPu⟩⟩
    exact (Nat.lt_succ_iff_lt_or_eq.mp hu).elim id fun heq ↦
      False.elim (hPs ((Fin.ext heq : u = ⟨s, hs⟩) ▸ hPu))

private lemma card_lt_initial_le [NeZero K] {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) {t : ℕ} (ht : t ≤ K * B 0) (j : Fin K) :
    (Finset.univ.filter fun s : Fin T ↦ s.1 < t ∧ a s = j).card ≤ B 0 := by
  let S := Finset.univ.filter fun s : Fin T ↦ s.1 < t ∧ a s = j
  have hsub : S.image Fin.val ⊆ Finset.Ico (j.1 * B 0) ((j.1 + 1) * B 0) := fun u hu ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hst, has⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_Ico.mpr ((div_eq_iff_bounds (hB 0)).mp
      (congrArg Fin.val ((ha.1 s (lt_of_lt_of_le hst ht)).symm.trans has)))
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.Ico (j.1 * B 0) ((j.1 + 1) * B 0)).card := Finset.card_le_card hsub
    _ = B 0 := by rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]

private lemma card_lt_initial_eq [NeZero K] {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) (hKB : K * B 0 ≤ T) (j : Fin K) :
    (Finset.univ.filter fun s : Fin T ↦ s.1 < K * B 0 ∧ a s = j).card = B 0 := by
  refine le_antisymm (card_lt_initial_le hB ha le_rfl j) ?_
  let S := Finset.univ.filter fun s : Fin T ↦ s.1 < K * B 0 ∧ a s = j
  have hsub : Finset.Ico (j.1 * B 0) ((j.1 + 1) * B 0) ⊆ S.image Fin.val := fun u hu ↦ by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hu
    have huK : u < K * B 0 := lt_of_lt_of_le hhi (Nat.mul_le_mul_right (B 0) j.2)
    refine Finset.mem_image.mpr ⟨⟨u, lt_of_lt_of_le huK hKB⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, huK, ?_⟩, rfl⟩
    rw [ha.1 ⟨u, lt_of_lt_of_le huK hKB⟩ huK]
    exact Fin.ext ((div_eq_iff_bounds (hB 0)).mpr ⟨hlo, hhi⟩)
  calc
    B 0 = (Finset.Ico (j.1 * B 0) ((j.1 + 1) * B 0)).card := by
      rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    _ ≤ (S.image Fin.val).card := Finset.card_le_card hsub
    _ = S.card := Finset.card_image_of_injective S Fin.val_injective

private lemma batchStateBefore_master_invariant [NeZero K] {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) :
    ∀ {t : ℕ}, K * B 0 ≤ t → t ≤ T →
      let st := batchStateBefore B a t
      st.rem < B (st.epoch st.curArm + 1) ∧
        ∀ j : Fin K, (Finset.univ.filter fun u : Fin T ↦ u.1 < t ∧ a u = j).card =
          cumBatch B (st.epoch j) +
            if st.rem = 0 then 0 else if j = st.curArm then B (st.epoch j + 1) - st.rem else 0 := by
  intro t ht₀ htT; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht₀
  induction k with
  | zero =>
    have hst := batchStateBefore_of_le_mul B a (t := K * B 0 + 0) (by omega)
    dsimp only; rw [hst]
    exact ⟨hB 1, fun j ↦ by simpa [cumBatch_zero] using card_lt_initial_eq hB ha (by omega) j⟩
  | succ k ih =>
    set s := K * B 0 + k
    have hs₀ : K * B 0 ≤ s := Nat.le_add_right _ _
    have hsT : s < T := by omega
    obtain ⟨hrem_lt, hcard⟩ := ih hs₀ hsT.le
    set st := batchStateBefore B a s; set act := a ⟨s, hsT⟩
    have hstep : batchStateBefore B a (K * B 0 + (k + 1)) = batchStateStep B st act := by
      rw [show K * B 0 + (k + 1) = s + 1 by omega]; exact batchStateBefore_succ_of_ge B a hs₀ hsT
    have hsucc : ∀ j : Fin K,
        (Finset.univ.filter fun u : Fin T ↦ u.1 < K * B 0 + (k + 1) ∧ a u = j).card =
          (Finset.univ.filter fun u : Fin T ↦ u.1 < s ∧ a u = j).card +
            if act = j then 1 else 0 := fun j ↦ by
      rw [show K * B 0 + (k + 1) = s + 1 by omega, filter_lt_succ_eq (P := fun u ↦ a u = j) hsT]
      split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp)]; rw [add_zero]]
    dsimp only; rw [hstep]
    by_cases hrem0 : st.rem = 0
    · by_cases hlen : B (st.epoch act + 1) ≤ 1
      · have hlen_eq : B (st.epoch act + 1) = 1 := le_antisymm hlen (hB _)
        rw [batchStateStep_of_rem_zero_le B hrem0 act hlen]; dsimp only
        refine ⟨hB _, fun j ↦ ?_⟩
        rw [hsucc j, hcard j]
        by_cases hj : j = act
        · subst hj; simp [hrem0, Function.update, cumBatch_succ, hlen_eq]
        · have hne : act ≠ j := Ne.symm hj; simp [hrem0, Function.update, hj, hne]
      · rw [batchStateStep_of_rem_zero_gt B hrem0 act hlen]; dsimp only
        have hpos : B (st.epoch act + 1) - 1 ≠ 0 := by omega
        refine ⟨by omega, fun j ↦ ?_⟩
        rw [hsucc j, hcard j]
        by_cases hj : j = act
        · subst hj; simp [hrem0, hpos]; omega
        · have hne : act ≠ j := Ne.symm hj; simp [hrem0, hpos, hj, hne]
    · have hact : act = st.curArm := ha.2 ⟨s, hsT⟩ hs₀ hrem0
      by_cases hrem1 : st.rem = 1
      · rw [batchStateStep_of_rem_one B hrem1 act]; dsimp only
        refine ⟨hB _, fun j ↦ ?_⟩
        rw [hsucc j, hcard j, hact]
        by_cases hj : j = st.curArm
        · subst hj
          have hB1 : 1 ≤ B (st.epoch st.curArm + 1) := hB _
          simp only [hrem0, ↓reduceIte, Function.update_self, cumBatch_succ]; omega
        · have hne : st.curArm ≠ j := Ne.symm hj; simp [hrem0, Function.update, hj, hne]
      · rw [batchStateStep_of_rem_gt_one B hrem0 hrem1 act]; dsimp only
        have hpos : st.rem - 1 ≠ 0 := by omega
        refine ⟨by omega, fun j ↦ ?_⟩
        rw [hsucc j, hcard j, hact]
        by_cases hj : j = st.curArm
        · subst hj; simp only [hrem0, hpos, ↓reduceIte]; omega
        · have hne : st.curArm ≠ j := Ne.symm hj; simp [hrem0, hpos, hj, hne]

private lemma sum_isSelectionRound_eq_cumBatch_sub [NeZero K] {B : ℕ → ℕ}
    {a : Fin T → Fin K} {t : ℕ} (ht₀ : K * B 0 ≤ t) (htT : t ≤ T) (i : Fin K) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t ∧ isSelectionRound B a s ∧ a s = i),
        B ((batchStateBefore B a s.1).epoch i + 1)) =
      cumBatch B (activeEpoch (batchStateBefore B a t) i) - B 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht₀
  induction k with
  | zero =>
    have hempty : (Finset.univ.filter
        fun s : Fin T ↦ s.1 < K * B 0 + 0 ∧ isSelectionRound B a s ∧ a s = i) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro ⟨hlt, ⟨hge, _⟩, _⟩; omega
    rw [hempty, Finset.sum_empty, batchStateBefore_of_le_mul B a (by omega)]; simp [activeEpoch]
  | succ k ih =>
    set s := K * B 0 + k
    have hs₀ : K * B 0 ≤ s := Nat.le_add_right _ _; have hsT : s < T := by omega
    have ihs := ih hs₀ hsT.le
    set st := batchStateBefore B a s
    rw [show K * B 0 + (k + 1) = s + 1 by omega,
      filter_lt_succ_eq (P := fun u : Fin T ↦ isSelectionRound B a u ∧ a u = i) hsT,
      show batchStateBefore B a (s + 1) = batchStateStep B st (a ⟨s, hsT⟩) from
        batchStateBefore_succ_of_ge B a hs₀ hsT]
    split_ifs with hsel
    · have hrem0 : st.rem = 0 := hsel.1.2
      rw [Finset.sum_insert (by simp), activeEpoch_step_of_rem_zero B hrem0]
      rw [activeEpoch_of_rem_zero hrem0] at ihs
      have hite : (if a ⟨s, hsT⟩ = i then st.epoch i + 1 else st.epoch i) = st.epoch i + 1 := by
        split_ifs with h
        · rfl
        · exact absurd hsel.2 h
      change B (st.epoch i + 1) + _ = _
      rw [ihs, hite, cumBatch_succ]; have := le_cumBatch_zero B (st.epoch i); omega
    · rw [ihs]
      by_cases hrem0 : st.rem = 0
      · have hne : a ⟨s, hsT⟩ ≠ i := fun h ↦ hsel ⟨⟨hs₀, hrem0⟩, h⟩
        rw [activeEpoch_step_of_rem_zero B hrem0, activeEpoch_of_rem_zero hrem0]; simp [hne]
      · rw [activeEpoch_step_of_rem_ne_zero B hrem0]

/-- Pull-count invariant `#{s < t | a s = j} = cumBatch B (ep_t j)` at selection rounds. -/
theorem FollowsBatchSchedule.card_lt_eq_cumBatch_of_isSelectionRound [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) {t : Fin T}
    (ht : isSelectionRound B a t) (j : Fin K) :
    (Finset.univ.filter fun s : Fin T ↦ s.1 < t.1 ∧ a s = j).card =
      cumBatch B ((batchStateBefore B a t.1).epoch j) := by
  simpa [ht.2] using (batchStateBefore_master_invariant hB ha ht.1 t.2.le).2 j
/-- At any selection round `t`, `pullCountBefore a t = cumBatch B (ep_t (a t))`. -/
theorem FollowsBatchSchedule.pullCountBefore_eq_cumBatch_of_isSelectionRound [NeZero K]
    {B : ℕ → ℕ} (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a)
    {t : Fin T} (ht : isSelectionRound B a t) :
    pullCountBefore a t = cumBatch B ((batchStateBefore B a t.1).epoch (a t)) :=
  ha.card_lt_eq_cumBatch_of_isSelectionRound hB ht (a t)
/-- At any selection round `t`, `cumBatch B ((batchStateBefore B a t.1).epoch j) ≤ t.1`. -/
theorem FollowsBatchSchedule.cumBatch_epoch_le_of_isSelectionRound [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) {t : Fin T}
    (ht : isSelectionRound B a t) (j : Fin K) :
    cumBatch B ((batchStateBefore B a t.1).epoch j) ≤ t.1 := by
  rw [← ha.card_lt_eq_cumBatch_of_isSelectionRound hB ht j]
  let S := Finset.univ.filter fun s : Fin T ↦ s.1 < t.1 ∧ a s = j
  have hsub : S.image Fin.val ⊆ Finset.range t.1 := fun u hu ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2.1
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.range t.1).card := Finset.card_le_card hsub
    _ = t.1 := Finset.card_range t.1
/-- At any selection round `t`, every arm's cumulative pull count is strictly below `T`. -/
theorem FollowsBatchSchedule.cumBatch_epoch_lt_horizon_of_isSelectionRound [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) {t : Fin T}
    (ht : isSelectionRound B a t) (j : Fin K) :
    cumBatch B ((batchStateBefore B a t.1).epoch j) < T :=
  lt_of_le_of_lt (ha.cumBatch_epoch_le_of_isSelectionRound hB ht j) t.2
/-- At any selection round `t`, every arm's epoch index satisfies `ep j < T`. -/
theorem FollowsBatchSchedule.epoch_lt_horizon_of_isSelectionRound [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) {t : Fin T}
    (ht : isSelectionRound B a t) (j : Fin K) :
    (batchStateBefore B a t.1).epoch j < T :=
  lt_of_lt_of_le (Nat.lt_of_succ_le (add_one_le_cumBatch hB _))
    (ha.cumBatch_epoch_lt_horizon_of_isSelectionRound hB ht j).le
/-- Strict epoch growth across distinct selection rounds selecting the same arm `i`. -/
theorem FollowsBatchSchedule.epoch_lt_of_isSelectionRound_lt [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) {t₁ t₂ : Fin T}
    {i : Fin K} (ht₁ : isSelectionRound B a t₁) (ht₂ : isSelectionRound B a t₂)
    (ha₁ : a t₁ = i) (hlt : t₁ < t₂) :
    (batchStateBefore B a t₁.1).epoch i < (batchStateBefore B a t₂.1).epoch i := by
  have hcard : (Finset.univ.filter fun s : Fin T ↦ s.1 < t₁.1 ∧ a s = i).card <
      (Finset.univ.filter fun s : Fin T ↦ s.1 < t₂.1 ∧ a s = i).card := by
    refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨hs1, hs2⟩ := (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, lt_trans hs1 hlt, hs2⟩
    · exact (lt_irrefl t₁.1)
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, hlt, ha₁⟩))).2.1
  rw [ha.card_lt_eq_cumBatch_of_isSelectionRound hB ht₁ i,
    ha.card_lt_eq_cumBatch_of_isSelectionRound hB ht₂ i] at hcard
  by_contra hge; exact Nat.not_le_of_gt hcard (monotone_cumBatch B (Nat.not_lt.mp hge))
/-- At-most-once epoch selection: at most one selection round picks arm `i` at epoch `m`. -/
theorem FollowsBatchSchedule.card_isSelectionRound_epoch_le_one [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a)
    (i : Fin K) (m : ℕ) :
    (Finset.univ.filter fun t : Fin T ↦
      isSelectionRound B a t ∧ a t = i ∧ (batchStateBefore B a t.1).epoch i = m).card ≤ 1 := by
  rw [Finset.card_le_one]; intro t₁ ht₁ t₂ ht₂
  obtain ⟨hs₁, ha₁, hm₁⟩ := (Finset.mem_filter.mp ht₁).2
  obtain ⟨hs₂, ha₂, hm₂⟩ := (Finset.mem_filter.mp ht₂).2
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd (hm₁.trans hm₂.symm) (ha.epoch_lt_of_isSelectionRound_lt hB hs₁ hs₂ ha₁ hlt).ne
  · rfl
  · exact absurd (hm₂.trans hm₁.symm) (ha.epoch_lt_of_isSelectionRound_lt hB hs₂ hs₁ ha₂ hgt).ne
/-- Batched pull-count bound `pullCount i a ≤ B 0 + ∑ B (ep_t i + 1)` over selection rounds. -/
theorem FollowsBatchSchedule.pullCount_le_add_sum_isSelectionRound [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) (i : Fin K) :
    pullCount i a ≤ B 0 +
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i),
        B ((batchStateBefore B a t.1).epoch i + 1) := by
  have hpc : pullCount i a = (Finset.univ.filter fun s : Fin T ↦ s.1 < T ∧ a s = i).card :=
    congrArg Finset.card (by ext s; simp : (Finset.univ.filter fun t : Fin T ↦ a t = i) = _)
  rw [hpc]
  rcases lt_or_ge T (K * B 0) with hlt | hge
  · exact (card_lt_initial_le hB ha hlt.le i).trans (Nat.le_add_right _ _)
  · obtain ⟨_, hcard⟩ := batchStateBefore_master_invariant hB ha hge le_rfl
    have hsum := sum_isSelectionRound_eq_cumBatch_sub (B := B) (a := a) hge le_rfl i
    have hfilt : (Finset.univ.filter
        fun s : Fin T ↦ s.1 < T ∧ isSelectionRound B a s ∧ a s = i) =
        Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i) := by ext s; simp
    rw [hfilt] at hsum; set stT := batchStateBefore B a T; have hcard_i := hcard i
    have hle_cum : cumBatch B (stT.epoch i) +
        (if stT.rem = 0 then 0 else if i = stT.curArm then B (stT.epoch i + 1) - stT.rem else 0) ≤
        cumBatch B (activeEpoch stT i) := by
      dsimp only [activeEpoch]; by_cases hrem0 : stT.rem = 0
      · simp [hrem0]
      · by_cases hi : stT.curArm = i
        · subst hi; simp [hrem0, cumBatch_succ]
        · have hne : i ≠ stT.curArm := Ne.symm hi; simp [hrem0, hi, hne]
    have := le_cumBatch_zero B (activeEpoch stT i); omega

/-- Binary event decomposition of the batched pull-count bound along a round predicate `E`. -/
theorem FollowsBatchSchedule.pullCount_le_add_split_isSelectionRound [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) (i : Fin K)
    (E : Fin T → Prop) [DecidablePred E] :
    pullCount i a ≤ B 0 +
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ E t),
        B ((batchStateBefore B a t.1).epoch i + 1)) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ ¬ E t),
        B ((batchStateBefore B a t.1).epoch i + 1) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i))
    (p := E) (f := fun t : Fin T ↦ B ((batchStateBefore B a t.1).epoch i + 1))).symm
  simp only [Finset.filter_filter, and_assoc] at hsplit
  rw [add_assoc, ← hsplit]; exact ha.pullCount_le_add_sum_isSelectionRound hB i

/-- Epoch-injection bound reducing selection-round batch sums to `(Finset.range T).filter Q`. -/
theorem FollowsBatchSchedule.sum_isSelectionRound_le_sum_range_filter [NeZero K] {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) {a : Fin T → Fin K} (ha : FollowsBatchSchedule B a) (i : Fin K)
    {E : Fin T → Prop} [DecidablePred E] {Q : ℕ → Prop} [DecidablePred Q]
    (himp : ∀ t : Fin T, isSelectionRound B a t → a t = i → E t →
      Q ((batchStateBefore B a t.1).epoch i)) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ E t),
      B ((batchStateBefore B a t.1).epoch i + 1)) ≤
      ∑ m ∈ (Finset.range T).filter Q, B (m + 1) := by
  let S := Finset.univ.filter fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ E t
  let φ : Fin T → ℕ := fun t ↦ (batchStateBefore B a t.1).epoch i
  have hinj : Set.InjOn φ (S : Set (Fin T)) := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    obtain ⟨hs₁, ha₁, _⟩ := (Finset.mem_filter.mp ht₁).2
    obtain ⟨hs₂, ha₂, _⟩ := (Finset.mem_filter.mp ht₂).2
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd hEq (ha.epoch_lt_of_isSelectionRound_lt hB hs₁ hs₂ ha₁ hlt).ne
    · rfl
    · exact absurd hEq.symm (ha.epoch_lt_of_isSelectionRound_lt hB hs₂ hs₁ ha₂ hgt).ne
  have hsub : S.image φ ⊆ (Finset.range T).filter Q := fun m hm ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hs, hai, hE⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ha.epoch_lt_horizon_of_isSelectionRound hB hs i), himp t hs hai hE⟩
  calc
    (∑ t ∈ S, B (φ t + 1)) = ∑ m ∈ S.image φ, B (m + 1) :=
      (Finset.sum_image (f := fun m ↦ B (m + 1)) hinj).symm
    _ ≤ ∑ m ∈ (Finset.range T).filter Q, B (m + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _

end BatchStateMachine

/-! ### 3. DP-KLUCB and DP-IMED Behavioral Policies -/

section Algorithms
variable {K T : ℕ}

/-- Cumulative noisy reward sum $\tilde{S}_{i, m_i}$ of arm $i$ strictly before round $t$. -/
def algNoisySum [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) (r : Fin T → ℝ)
    (ξ : Fin K × Fin T → ℝ) (t : Fin T) (i : Fin K) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1 ∧ a s = i), r s) +
    ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ l.1 ≤ (batchStateBefore B a t.1).epoch i), ξ (i, l)
/-- Private empirical mean $\tilde{\mu}_{i, m_i} = \tilde{S}_{i, m_i} / n_{m_i}$ at round $t$. -/
noncomputable def algPrivateMean [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K) (r : Fin T → ℝ)
    (ξ : Fin K × Fin T → ℝ) (t : Fin T) (i : Fin K) : ℝ :=
  algNoisySum B a r ξ t i / (cumBatch B ((batchStateBefore B a t.1).epoch i) : ℝ)

private lemma algNoisySum_congr [NeZero K] (B : ℕ → ℕ) {a a' : Fin T → Fin K} {r r' : Fin T → ℝ}
    (ξ : Fin K × Fin T → ℝ) {t : Fin T} (h : ∀ s : Fin T, s < t → a s = a' s ∧ r s = r' s)
    (i : Fin K) : algNoisySum B a r ξ t i = algNoisySum B a' r' ξ t i := by
  have hst : batchStateBefore B a t.1 = batchStateBefore B a' t.1 :=
    batchStateBefore_congr B fun s hs ↦ (h s hs).1
  dsimp only [algNoisySum]; rw [hst]; congr 1
  have hfilt : (Finset.univ.filter fun s : Fin T ↦ s.1 < t.1 ∧ a s = i) =
      Finset.univ.filter fun s : Fin T ↦ s.1 < t.1 ∧ a' s = i := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hs, ha⟩ ↦ ⟨hs, (h s hs).1 ▸ ha⟩, fun ⟨hs, ha⟩ ↦ ⟨hs, (h s hs).1.symm ▸ ha⟩⟩
  rw [hfilt]; exact Finset.sum_congr rfl fun s hs ↦ (h s (Finset.mem_filter.mp hs).2.1).2

private lemma algPrivateMean_congr [NeZero K] (B : ℕ → ℕ) {a a' : Fin T → Fin K}
    {r r' : Fin T → ℝ} (ξ : Fin K × Fin T → ℝ) {t : Fin T}
    (h : ∀ s : Fin T, s < t → a s = a' s ∧ r s = r' s) (i : Fin K) :
    algPrivateMean B a r ξ t i = algPrivateMean B a' r' ξ t i := by
  dsimp only [algPrivateMean]
  rw [algNoisySum_congr B ξ h i, batchStateBefore_congr B (fun s hs ↦ (h s hs).1)]

private lemma measurable_algPrivateMean [NeZero K] (B : ℕ → ℕ) (a : Fin T → Fin K)
    (r : Fin T → ℝ) (t : Fin T) (i : Fin K) :
    Measurable (fun ξ : Fin K × Fin T → ℝ ↦ algPrivateMean B a r ξ t i) :=
  (measurable_const.add (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply (i, l))).div_const _

/-- DP-KLUCB arm score $\bar{\mu}_i(t)$ at 0-indexed round $t$ given `ep` and `μHat`. -/
noncomputable def klucbArmScore (ε : ℝ) (B : ℕ → ℕ) (t : ℕ) (ep : Fin K → ℕ)
    (μHat : Fin K → ℝ) (i : Fin K) : ℝ :=
  klucbScore ε (μHat i) (Real.log ((t + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ))
theorem klucbArmScore_def (ε : ℝ) (B : ℕ → ℕ) (t : ℕ) (ep : Fin K → ℕ)
    (μHat : Fin K → ℝ) (i : Fin K) :
    klucbArmScore ε B t ep μHat i =
      klucbScore ε (μHat i) (Real.log ((t + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ)) := rfl
/-- DP-IMED arm score $n_{m_i} \mathrm{d}_\epsilon([\tilde{\mu}_i]_0^1, [\tilde{\mu}^\star]_0^1) +
\log n_{m_i}$ given `ep` and `μHat`. -/
noncomputable def imedArmScore [NeZero K] (ε : ℝ) (B : ℕ → ℕ) (ep : Fin K → ℕ)
    (μHat : Fin K → ℝ) (i : Fin K) : ℝ :=
  let maxMean := Finset.univ.sup' Finset.univ_nonempty μHat
  (cumBatch B (ep i) : ℝ) * privateTransportDiv ε (unitClip (μHat i)) (unitClip maxMean) +
    Real.log (cumBatch B (ep i) : ℝ)
theorem imedArmScore_def [NeZero K] (ε : ℝ) (B : ℕ → ℕ) (ep : Fin K → ℕ)
    (μHat : Fin K → ℝ) (i : Fin K) :
    imedArmScore ε B ep μHat i =
      (cumBatch B (ep i) : ℝ) *
          privateTransportDiv ε (unitClip (μHat i))
            (unitClip (Finset.univ.sup' Finset.univ_nonempty μHat)) +
        Real.log (cumBatch B (ep i) : ℝ) := rfl
/-- Existence of an empirical-maximum arm `i'` with `imedArmScore = log (cumBatch B (ep i'))`. -/
theorem exists_imedArmScore_eq_log [NeZero K] (ε : ℝ) (B : ℕ → ℕ) (ep : Fin K → ℕ)
    (μHat : Fin K → ℝ) :
    ∃ i' : Fin K, μHat i' = Finset.univ.sup' Finset.univ_nonempty μHat ∧
      imedArmScore ε B ep μHat i' = Real.log (cumBatch B (ep i') : ℝ) := by
  obtain ⟨i', _, hi'⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin K)) μHat
  refine ⟨i', hi'.symm, ?_⟩
  dsimp only [imedArmScore]; rw [← hi', privateTransportDiv_self (unitClip_mem_Icc _)]; ring

/-- Deterministic tie-breaking argmin selecting the least index in `Fin K` minimizing `f`. -/
noncomputable def finArgmin [NeZero K] (f : Fin K → ℝ) : Fin K :=
  have hne : (Finset.univ.filter fun i : Fin K ↦ ∀ j : Fin K, f i ≤ f j).Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin K)) f
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
      fun j ↦ hi₀ ▸ Finset.inf'_le f (Finset.mem_univ j)⟩⟩
  (Finset.univ.filter fun i : Fin K ↦ ∀ j : Fin K, f i ≤ f j).min' hne
/-- Minimality `f (finArgmin f) ≤ f j` for all `j : Fin K`. -/
theorem finArgmin_le [NeZero K] (f : Fin K → ℝ) (j : Fin K) : f (finArgmin f) ≤ f j := by
  let S := Finset.univ.filter fun i : Fin K ↦ ∀ k : Fin K, f i ≤ f k
  exact (Finset.mem_filter.mp (Finset.min'_mem S _ : finArgmin f ∈ S)).2 j
private lemma finArgmin_eq_iff [NeZero K] (f : Fin K → ℝ) (i : Fin K) :
    finArgmin f = i ↔ (∀ j : Fin K, f i ≤ f j) ∧ ∀ k : Fin K, k < i → f i < f k := by
  let S := Finset.univ.filter fun u : Fin K ↦ ∀ j : Fin K, f u ≤ f j
  have hne : S.Nonempty := ⟨finArgmin f, Finset.min'_mem S _⟩
  change S.min' hne = i ↔ _
  refine ⟨?_, fun ⟨hi_le, hlt⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hne)).2, fun k hk ↦ ?_⟩
    by_contra hnot; have hk_le := not_lt.mp hnot
    exact not_le_of_gt hk (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      fun j ↦ hk_le.trans ((Finset.mem_filter.mp (Finset.min'_mem S hne)).2 j)⟩))
  · rcases lt_or_eq_of_le (Finset.min'_le S i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_le⟩)) with hmin_lt | hEq
    · exact absurd ((Finset.mem_filter.mp (Finset.min'_mem S hne)).2 i)
        (not_le_of_gt (hlt _ hmin_lt))
    · exact hEq
/-- Deterministic tie-breaking argmax selecting the least index in `Fin K` maximizing `f`. -/
noncomputable def finArgmax [NeZero K] (f : Fin K → ℝ) : Fin K := finArgmin (fun i ↦ -f i)
/-- Maximality `f j ≤ f (finArgmax f)` for all `j : Fin K`. -/
theorem le_finArgmax [NeZero K] (f : Fin K → ℝ) (j : Fin K) : f j ≤ f (finArgmax f) :=
  neg_le_neg_iff.mp (finArgmin_le (fun i ↦ -f i) j)

private lemma measurable_of_countable_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] {φ : Ω → α}
    (h : ∀ a : α, MeasurableSet {ω : Ω | φ ω = a}) : Measurable φ := fun s _ ↦ by
  classical
  have hpre : φ ⁻¹' s = ⋃ a : α, if a ∈ s then {ω : Ω | φ ω = a} else ∅ := by ext ω; simp
  rw [hpre]; refine MeasurableSet.iUnion fun a ↦ ?_
  split_ifs <;> [exact h a; exact MeasurableSet.empty]
private lemma measurable_finArgmin [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {g : Fin K → Ω → ℝ} (hg : ∀ i : Fin K, Measurable (g i)) :
    Measurable (fun ω : Ω ↦ finArgmin (fun i ↦ g i ω)) :=
  measurable_of_countable_singleton fun i ↦ by
    have hset : {ω : Ω | finArgmin (fun j ↦ g j ω) = i} =
        (⋂ j : Fin K, {ω : Ω | g i ω ≤ g j ω}) ∩
          ⋂ k : Fin K, ⋂ (_ : k < i), {ω : Ω | g i ω < g k ω} := by ext ω; simp [finArgmin_eq_iff]
    rw [hset]
    exact (MeasurableSet.iInter fun j ↦ measurableSet_le (hg i) (hg j)).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hg i) (hg k))
private lemma measurable_finArgmax [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {g : Fin K → Ω → ℝ} (hg : ∀ i : Fin K, Measurable (g i)) :
    Measurable (fun ω : Ω ↦ finArgmax (fun i ↦ g i ω)) :=
  measurable_finArgmin fun i ↦ (hg i).neg
private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable (fun ω : Ω ↦ s.sup' hs (fun i ↦ g i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hEq : (fun ω : Ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ g i ω)) =
        fun ω : Ω ↦ max (g a ω) (t.sup' hne (fun i ↦ g i ω)) :=
      funext fun _ ↦ Finset.sup'_cons hne _
    rw [hEq]
    exact (hg a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- Generic batched deterministic policy executing initial exploration, active continuations, and
`selectArm` at selection rounds. -/
noncomputable def batchedDetPolicy [NeZero K] (B : ℕ → ℕ)
    (selectArm : (t : Fin T) → (Fin K → ℕ) → (Fin K → ℝ) → Fin K)
    (ξ : Fin K × Fin T → ℝ) : DeterministicPolicy K T where
  step t a r :=
    if ht : t.1 < K * B 0 then ⟨t.1 / B 0, div_lt_of_lt_mul_right ht⟩
    else if (batchStateBefore B a t.1).rem ≠ 0 then (batchStateBefore B a t.1).curArm
    else selectArm t (batchStateBefore B a t.1).epoch (algPrivateMean B a r ξ t)
  congr_prefix t {a a' r r'} h := by
    have hst : batchStateBefore B a t.1 = batchStateBefore B a' t.1 :=
      batchStateBefore_congr B fun s hs ↦ (h s hs).1
    have hμ : algPrivateMean B a r ξ t = algPrivateMean B a' r' ξ t :=
      funext fun i ↦ algPrivateMean_congr B ξ h i
    split_ifs with ht <;> simp_all
private lemma step_batchedDetPolicy_of_isSelectionRound [NeZero K] (B : ℕ → ℕ)
    (selectArm : (t : Fin T) → (Fin K → ℕ) → (Fin K → ℝ) → Fin K)
    (ξ : Fin K × Fin T → ℝ) {t : Fin T} {a : Fin T → Fin K} (r : Fin T → ℝ)
    (ht : isSelectionRound B a t) :
    (batchedDetPolicy B selectArm ξ).step t a r =
      selectArm t (batchStateBefore B a t.1).epoch (algPrivateMean B a r ξ t) := by
  dsimp only [batchedDetPolicy]
  split_ifs with h1 h2
  · exact absurd h1 (not_lt.mpr ht.1)
  · exact absurd ht.2 h2
  · rfl
/-- Every run trajectory of `batchedDetPolicy` satisfies `FollowsBatchSchedule`. -/
theorem followsBatchSchedule_run_batchedDetPolicy [NeZero K] (B : ℕ → ℕ)
    (selectArm : (t : Fin T) → (Fin K → ℕ) → (Fin K → ℝ) → Fin K)
    (ξ : Fin K × Fin T → ℝ) (r : Fin T → ℝ) :
    FollowsBatchSchedule B ((batchedDetPolicy B selectArm ξ).run r) := by
  set a := (batchedDetPolicy B selectArm ξ).run r
  have hstep : ∀ s : Fin T, (batchedDetPolicy B selectArm ξ).step s a r = a s :=
    ((batchedDetPolicy B selectArm ξ).run_eq_iff r a).mp rfl
  refine ⟨fun s hs ↦ ?_, fun s hs₀ hrem ↦ ?_⟩
  · have hs_eq := hstep s; dsimp only [batchedDetPolicy] at hs_eq
    split_ifs at hs_eq; exact hs_eq.symm
  · have : ¬ s.1 < K * B 0 := not_lt.mpr hs₀
    have hs_eq := hstep s; dsimp only [batchedDetPolicy] at hs_eq
    split_ifs at hs_eq; exact hs_eq.symm
/-- Measurability of `ξ ↦ (batchedDetPolicy B selectArm ξ).step t a r`. -/
theorem measurable_step_batchedDetPolicy [NeZero K] (B : ℕ → ℕ)
    (selectArm : (t : Fin T) → (Fin K → ℕ) → (Fin K → ℝ) → Fin K)
    (hsel : ∀ (t : Fin T) (ep : Fin K → ℕ) (μHat : (Fin K × Fin T → ℝ) → Fin K → ℝ),
      (∀ i : Fin K, Measurable (fun ξ ↦ μHat ξ i)) →
      Measurable (fun ξ ↦ selectArm t ep (μHat ξ)))
    (t : Fin T) (a : Fin T → Fin K) (r : Fin T → ℝ) :
    Measurable (fun ξ : Fin K × Fin T → ℝ ↦ (batchedDetPolicy B selectArm ξ).step t a r) := by
  by_cases ht : t.1 < K * B 0
  · have hEq : (fun ξ ↦ (batchedDetPolicy B selectArm ξ).step t a r) =
        fun _ ↦ ⟨t.1 / B 0, div_lt_of_lt_mul_right ht⟩ :=
      funext fun _ ↦ by dsimp only [batchedDetPolicy]; split_ifs; rfl
    rw [hEq]; exact measurable_const
  · by_cases hrem : (batchStateBefore B a t.1).rem ≠ 0
    · have hEq : (fun ξ ↦ (batchedDetPolicy B selectArm ξ).step t a r) =
          fun _ ↦ (batchStateBefore B a t.1).curArm :=
        funext fun _ ↦ by dsimp only [batchedDetPolicy]; split_ifs; rfl
      rw [hEq]; exact measurable_const
    · have hEq : (fun ξ ↦ (batchedDetPolicy B selectArm ξ).step t a r) =
          fun ξ ↦ selectArm t (batchStateBefore B a t.1).epoch (algPrivateMean B a r ξ t) :=
        funext fun _ ↦ by dsimp only [batchedDetPolicy]; split_ifs; rfl
      rw [hEq]
      exact hsel t (batchStateBefore B a t.1).epoch (fun ξ ↦ algPrivateMean B a r ξ t)
        (fun i ↦ measurable_algPrivateMean B a r t i)

/-- Selection-round arm rule of DP-KLUCB maximizing `klucbArmScore` with least-index tie-break. -/
noncomputable def klucbSelectArm [NeZero K] (ε : ℝ) (B : ℕ → ℕ) (t : Fin T)
    (ep : Fin K → ℕ) (μHat : Fin K → ℝ) : Fin K :=
  finArgmax (klucbArmScore ε B t.1 ep μHat)
/-- Selection-round arm rule of DP-IMED minimizing `imedArmScore` with least-index tie-break. -/
noncomputable def imedSelectArm [NeZero K] (ε : ℝ) (B : ℕ → ℕ) (_t : Fin T)
    (ep : Fin K → ℕ) (μHat : Fin K → ℝ) : Fin K :=
  finArgmin (imedArmScore ε B ep μHat)
private lemma measurable_klucbSelectArm [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℝ} (hε : 0 ≤ ε) (B : ℕ → ℕ) (s : Fin T) (ep : Fin K → ℕ)
    (μHat : Ω → Fin K → ℝ) (hμ : ∀ i : Fin K, Measurable (fun ω ↦ μHat ω i)) :
    Measurable (fun ω : Ω ↦ klucbSelectArm ε B s ep (μHat ω)) :=
  measurable_finArgmax (g := fun i ω ↦ klucbArmScore ε B s.1 ep (μHat ω) i) fun i ↦
    (measurable_klucbScore hε
      (Real.log ((s.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ))).comp (hμ i)
private lemma measurable_imedSelectArm [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℝ} (hε : 0 ≤ ε) (B : ℕ → ℕ) (s : Fin T) (ep : Fin K → ℕ)
    (μHat : Ω → Fin K → ℝ) (hμ : ∀ i : Fin K, Measurable (fun ω ↦ μHat ω i)) :
    Measurable (fun ω : Ω ↦ imedSelectArm ε B s ep (μHat ω)) := by
  refine measurable_finArgmin (g := fun i ω ↦ imedArmScore ε B ep (μHat ω) i) fun i ↦ ?_
  have hmax : Measurable (fun ω : Ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ μHat ω j)) :=
    measurable_finset_sup' Finset.univ Finset.univ_nonempty (fun j ω ↦ μHat ω j) fun j _ ↦ hμ j
  have hdiv := (measurable_privateTransportDiv_unitClip hε).comp ((hμ i).prodMk hmax)
  exact (hdiv.const_mul (cumBatch B (ep i) : ℝ)).add_const (Real.log (cumBatch B (ep i) : ℝ))

/-- Deterministic seed-indexed policy underlying DP-KLUCB for fixed Laplace noise table `ξ`. -/
noncomputable def dpKLUCBDet [NeZero K] (ε : ℝ) (B : ℕ → ℕ) (T : ℕ)
    (ξ : Fin K × Fin T → ℝ) : DeterministicPolicy K T :=
  batchedDetPolicy B (klucbSelectArm ε B) ξ
/-- Deterministic seed-indexed policy underlying DP-IMED for fixed Laplace noise table `ξ`. -/
noncomputable def dpIMEDDet [NeZero K] (ε : ℝ) (B : ℕ → ℕ) (T : ℕ)
    (ξ : Fin K × Fin T → ℝ) : DeterministicPolicy K T :=
  batchedDetPolicy B (imedSelectArm ε B) ξ
/-- Noise-table measurability of `dpKLUCBDet` step selection for `0 ≤ ε`. -/
theorem measurable_step_dpKLUCBDet [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) (B : ℕ → ℕ)
    (t : Fin T) (a : Fin T → Fin K) (r : Fin T → ℝ) :
    Measurable (fun ξ : Fin K × Fin T → ℝ ↦ (dpKLUCBDet ε B T ξ).step t a r) :=
  measurable_step_batchedDetPolicy B (klucbSelectArm ε B) (measurable_klucbSelectArm hε B) t a r
/-- Noise-table measurability of `dpIMEDDet` step selection for `0 ≤ ε`. -/
theorem measurable_step_dpIMEDDet [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) (B : ℕ → ℕ)
    (t : Fin T) (a : Fin T → Fin K) (r : Fin T → ℝ) :
    Measurable (fun ξ : Fin K × Fin T → ℝ ↦ (dpIMEDDet ε B T ξ).step t a r) :=
  measurable_step_batchedDetPolicy B (imedSelectArm ε B) (measurable_imedSelectArm hε B) t a r

private lemma isProb_laplacePi (K T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε)) :=
  isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) 0
/-- Behavioral `BanditPolicy` realization of DP-KLUCB over `laplacePiMeasure 0 (1 / ε)`. -/
noncomputable def dpKLUCBPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℕ)
    (T : ℕ) : BanditPolicy K T :=
  have : IsProbabilityMeasure (laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε)) :=
    isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) 0
  BanditPolicy.ofRandomized (laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε))
    (dpKLUCBDet ε B T) (measurable_step_dpKLUCBDet hε.le B)
/-- Behavioral `BanditPolicy` realization of DP-IMED over `laplacePiMeasure 0 (1 / ε)`. -/
noncomputable def dpIMEDPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℕ)
    (T : ℕ) : BanditPolicy K T :=
  have : IsProbabilityMeasure (laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε)) :=
    isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) 0
  BanditPolicy.ofRandomized (laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε))
    (dpIMEDDet ε B T) (measurable_step_dpIMEDDet hε.le B)

end Algorithms

/-! ### 4. Pure Global Differential Privacy of DP-KLUCB and DP-IMED -/

section PrivacyAnalysis
variable {K T : ℕ}

private lemma activeEpoch_succ_at_tStar [NeZero K] {B : ℕ → ℕ} {a : Fin T → Fin K}
    (ha : FollowsBatchSchedule B a) (tStar : Fin T) :
    activeEpoch (batchStateBefore B a (tStar.1 + 1)) (a tStar) =
      if tStar.1 < K * B 0 then 0 else (batchStateBefore B a tStar.1).epoch (a tStar) + 1 := by
  by_cases hlt : tStar.1 < K * B 0
  · simp [hlt, batchStateBefore_of_le_mul B a (t := tStar.1 + 1) (by omega), activeEpoch]
  · have hge : K * B 0 ≤ tStar.1 := not_lt.mp hlt
    simp only [hlt, ↓reduceIte]; rw [batchStateBefore_succ_of_ge B a hge tStar.2]
    set st := batchStateBefore B a tStar.1
    by_cases hrem : st.rem = 0
    · rw [activeEpoch_step_of_rem_zero B hrem]; simp
    · rw [activeEpoch_step_of_rem_ne_zero B hrem]
      have hcur : st.curArm = a tStar := (ha.2 tStar hge hrem).symm
      simp [activeEpoch, hrem, hcur]

/-- Single-coordinate Laplace noise shift coupling: for any reward lists `r, r' ∈ [0, 1]^T`
differing in at most one round and any trajectory `a`, there exists `δ : Fin K × Fin T → ℝ` with
`‖δ‖₁ ≤ 1` transporting `(batchedDetPolicy B selectArm ξ).run r = a` to
`(batchedDetPolicy B selectArm (ξ + δ)).run r' = a`. -/
theorem exists_noise_shift_batchedDetPolicy [NeZero K] {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    (selectArm : (t : Fin T) → (Fin K → ℕ) → (Fin K → ℝ) → Fin K)
    {r r' : Fin T → ℝ} (hAdj : AdjacentListsOn (Set.Icc 0 1) r r') (a : Fin T → Fin K) :
    ∃ δ : Fin K × Fin T → ℝ, (∑ p : Fin K × Fin T, |δ p| ≤ 1) ∧
      ∀ ξ : Fin K × Fin T → ℝ, (batchedDetPolicy B selectArm ξ).run r = a →
        (batchedDetPolicy B selectArm (ξ + δ)).run r' = a := by
  classical
  rcases hAdj with ⟨hr, hr', hAdj0⟩
  obtain ⟨tStar, htStar⟩ := (InformationTheory.adjacentDatasets_iff r r').mp hAdj0
  set iStar : Fin K := a tStar
  set mStar : ℕ := activeEpoch (batchStateBefore B a (tStar.1 + 1)) iStar
  by_cases hex : ∃ t₀ : Fin T, tStar < t₀ ∧ isSelectionRound B a t₀
  · by_cases hfb : FollowsBatchSchedule B a
    · obtain ⟨t₀, ht₀_gt, ht₀_sel⟩ := hex
      have hm_le_ep0 : mStar ≤ (batchStateBefore B a t₀.1).epoch iStar := by
        have hmono : mStar ≤ activeEpoch (batchStateBefore B a t₀.1) iStar :=
          monotone_activeEpoch B a iStar (Nat.succ_le_of_lt ht₀_gt)
        rwa [activeEpoch_of_rem_zero ht₀_sel.2] at hmono
      have hm_lt_T : mStar < T :=
        lt_of_le_of_lt hm_le_ep0 (hfb.epoch_lt_horizon_of_isSelectionRound hB ht₀_sel iStar)
      let pStar : Fin K × Fin T := (iStar, ⟨mStar, hm_lt_T⟩)
      let δ : Fin K × Fin T → ℝ := fun p ↦ if p = pStar then r tStar - r' tStar else 0
      have hδ_sum : ∑ p : Fin K × Fin T, |δ p| ≤ 1 := by
        rw [Finset.sum_eq_single pStar]
        · simp only [δ, ↓reduceIte, abs_le]
          exact ⟨by linarith [(hr tStar).1, (hr' tStar).2],
            by linarith [(hr tStar).2, (hr' tStar).1]⟩
        · intro p _ hp; simp [δ, hp]
        · intro hnot; exact absurd (Finset.mem_univ pStar) hnot
      refine ⟨δ, hδ_sum, fun ξ hrun ↦ ?_⟩
      rw [DeterministicPolicy.run_eq_iff] at hrun ⊢
      intro t; rw [← hrun t]; dsimp only [batchedDetPolicy]
      split_ifs with ht hrem
      · rfl
      · rfl
      · have hsel : isSelectionRound B a t := ⟨not_lt.mp ht, not_ne_iff.mp hrem⟩
        congr 1; funext i; dsimp only [algPrivateMean]; congr 1; dsimp only [algNoisySum]
        set S := Finset.univ.filter fun s : Fin T ↦ s.1 < t.1 ∧ a s = i
        set L := Finset.univ.filter fun l : Fin T ↦ l.1 ≤ (batchStateBefore B a t.1).epoch i
        by_cases hi : i = iStar
        · subst hi
          rcases le_or_gt t tStar with hle | hgt
          · have hS_eq : ∑ s ∈ S, r' s = ∑ s ∈ S, r s :=
              Finset.sum_congr rfl fun s hs ↦
                (htStar s (ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hs).2.1 hle))).symm
            have hep_lt : (batchStateBefore B a t.1).epoch iStar < mStar := by
              have htStar_ge : ¬ tStar.1 < K * B 0 := not_lt.mpr (le_trans hsel.1 hle)
              have hm_eq : mStar = (batchStateBefore B a tStar.1).epoch iStar + 1 := by
                simpa [mStar, iStar, htStar_ge] using activeEpoch_succ_at_tStar hfb tStar
              have hmono : (batchStateBefore B a t.1).epoch iStar ≤
                  (batchStateBefore B a tStar.1).epoch iStar :=
                monotone_epoch_batchStateBefore B a iStar hle
              omega
            have hL_eq : ∑ l ∈ L, (ξ + δ) (iStar, l) = ∑ l ∈ L, ξ (iStar, l) :=
              Finset.sum_congr rfl fun l hl ↦ by
                have hl_lt : l.1 < mStar := lt_of_le_of_lt (Finset.mem_filter.mp hl).2 hep_lt
                have hne : (iStar, l) ≠ pStar := fun h ↦
                  hl_lt.ne (congrArg (fun p : Fin K × Fin T ↦ p.2.1) h)
                simp [Pi.add_apply, δ, hne]
            rw [hS_eq, hL_eq]
          · have htStar_mem : tStar ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, rfl⟩
            have hm_le_ep : mStar ≤ (batchStateBefore B a t.1).epoch iStar := by
              have hmono : mStar ≤ activeEpoch (batchStateBefore B a t.1) iStar :=
                monotone_activeEpoch B a iStar (Nat.succ_le_of_lt hgt)
              rwa [activeEpoch_of_rem_zero hsel.2] at hmono
            have hlStar_mem : (⟨mStar, hm_lt_T⟩ : Fin T) ∈ L :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_le_ep⟩
            have hS_diff : (∑ s ∈ S, r' s) - (∑ s ∈ S, r s) = r' tStar - r tStar := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single tStar]
              · intro s _ hs; rw [htStar s hs, sub_self]
              · intro hnot; exact absurd htStar_mem hnot
            have hL_diff : (∑ l ∈ L, (ξ + δ) (iStar, l)) - (∑ l ∈ L, ξ (iStar, l)) =
                r tStar - r' tStar := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨mStar, hm_lt_T⟩]
              · simp [Pi.add_apply, δ, pStar]
              · intro l _ hl
                have hne : (iStar, l) ≠ pStar := fun h ↦ hl (congrArg Prod.snd h)
                simp [Pi.add_apply, δ, hne]
              · intro hnot; exact absurd hlStar_mem hnot
            linarith
        · have hS_eq : ∑ s ∈ S, r' s = ∑ s ∈ S, r s :=
            Finset.sum_congr rfl fun s hs ↦
              (htStar s fun h ↦ hi (((Finset.mem_filter.mp hs).2.2).symm.trans (congrArg a h))).symm
          have hL_eq : ∑ l ∈ L, (ξ + δ) (i, l) = ∑ l ∈ L, ξ (i, l) :=
            Finset.sum_congr rfl fun l _ ↦ by
              have hne : (i, l) ≠ pStar := fun h ↦ hi (congrArg Prod.fst h)
              simp [Pi.add_apply, δ, hne]
          rw [hS_eq, hL_eq]
    · exact ⟨0, by simp, fun ξ hrun ↦
        False.elim (hfb (hrun ▸ followsBatchSchedule_run_batchedDetPolicy B selectArm ξ r))⟩
  · push Not at hex
    refine ⟨0, by simp, fun ξ hrun ↦ ?_⟩
    rw [add_zero]; rw [DeterministicPolicy.run_eq_iff] at hrun ⊢
    intro t; rw [← hrun t]; dsimp only [batchedDetPolicy]
    split_ifs with ht hrem
    · rfl
    · rfl
    · have hsel : isSelectionRound B a t := ⟨not_lt.mp ht, not_ne_iff.mp hrem⟩
      have hle : t ≤ tStar := by by_contra hnot; exact hex t (not_le.mp hnot) hsel
      congr 1; funext i; dsimp only [algPrivateMean, algNoisySum]; congr 2
      exact Finset.sum_congr rfl fun s hs ↦
        (htStar s (ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hs).2.1 hle))).symm

/-- Pure `ε`-View DP on `[0, 1]` for randomized `batchedDetPolicy` over `laplacePiMeasure`. -/
theorem isViewDPOn_ofRandomized_batchedDetPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    {selectArm : (t : Fin T) → (Fin K → ℕ) → (Fin K → ℝ) → Fin K}
    (P : Measure (Fin K × Fin T → ℝ)) [IsProbabilityMeasure P]
    (hP : P = InformationTheory.laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε))
    (hf : ∀ t a r, Measurable fun ξ ↦ (batchedDetPolicy B selectArm ξ).step t a r) :
    IsViewDPOn (Set.Icc 0 1) (BanditPolicy.ofRandomized P (batchedDetPolicy B selectArm) hf) ε :=
  isViewDPOn_ofRandomized_laplacePiMeasure hε P hP (batchedDetPolicy B selectArm) hf
    fun _ _ hAdj a ↦ exists_noise_shift_batchedDetPolicy hB selectArm hAdj a

/-- Pure `ε`-View differential privacy of `dpKLUCBPolicy` for rewards in `[0, 1]`. -/
theorem isViewDPOn_dpKLUCBPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℕ)
    (hB : ∀ m, 0 < B m) (T : ℕ) :
    IsViewDPOn (Set.Icc 0 1) (dpKLUCBPolicy (K := K) hε B T) ε := by
  have := isProb_laplacePi K T hε
  exact isViewDPOn_ofRandomized_batchedDetPolicy hε hB _ rfl (measurable_step_dpKLUCBDet hε.le B)
/-- Pure `ε`-Table differential privacy of `dpKLUCBPolicy` for rewards in `[0, 1]`. -/
theorem isTableDPOn_dpKLUCBPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℕ)
    (hB : ∀ m, 0 < B m) (T : ℕ) :
    IsTableDPOn (Set.Icc 0 1) (dpKLUCBPolicy (K := K) hε B T) ε :=
  (isTableDPOn_iff_isViewDPOn (Set.Icc 0 1) _ ε).mpr (isViewDPOn_dpKLUCBPolicy hε B hB T)
/-- Adaptive continual release pure `ε`-DP of `dpKLUCBPolicy` for rewards in `[0, 1]`. -/
theorem isAdaptiveContinualPureDPOn_dpKLUCBPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε)
    (B : ℕ → ℕ) (hB : ∀ m, 0 < B m) (T : ℕ) :
    IsAdaptiveContinualPureDPOn (Set.Icc 0 1) (dpKLUCBPolicy (K := K) hε B T) ε :=
  (isViewDPOn_dpKLUCBPolicy hε B hB T).isAdaptiveContinualPureDPOn

/-- Pure `ε`-View differential privacy of `dpIMEDPolicy` for rewards in `[0, 1]`. -/
theorem isViewDPOn_dpIMEDPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℕ)
    (hB : ∀ m, 0 < B m) (T : ℕ) :
    IsViewDPOn (Set.Icc 0 1) (dpIMEDPolicy (K := K) hε B T) ε := by
  have := isProb_laplacePi K T hε
  exact isViewDPOn_ofRandomized_batchedDetPolicy hε hB _ rfl (measurable_step_dpIMEDDet hε.le B)
/-- Pure `ε`-Table differential privacy of `dpIMEDPolicy` for rewards in `[0, 1]`. -/
theorem isTableDPOn_dpIMEDPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℕ)
    (hB : ∀ m, 0 < B m) (T : ℕ) :
    IsTableDPOn (Set.Icc 0 1) (dpIMEDPolicy (K := K) hε B T) ε :=
  (isTableDPOn_iff_isViewDPOn (Set.Icc 0 1) _ ε).mpr (isViewDPOn_dpIMEDPolicy hε B hB T)
/-- Adaptive continual release pure `ε`-DP of `dpIMEDPolicy` for rewards in `[0, 1]`. -/
theorem isAdaptiveContinualPureDPOn_dpIMEDPolicy [NeZero K] {ε : ℝ} (hε : 0 < ε)
    (B : ℕ → ℕ) (hB : ∀ m, 0 < B m) (T : ℕ) :
    IsAdaptiveContinualPureDPOn (Set.Icc 0 1) (dpIMEDPolicy (K := K) hε B T) ε :=
  (isViewDPOn_dpIMEDPolicy hε B hB T).isAdaptiveContinualPureDPOn

end PrivacyAnalysis

/-! ### 5. Reward-Stack Execution Invariants and Expected-Pulls Bridges -/

section RunStackInvariants
variable {K T : ℕ}

/-- Noisy cumulative reward sum of arm `j` at epoch `m` read from reward stack `st` and `ξ`. -/
def stackEpochSum (B : ℕ → ℕ) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ)
    (j : Fin K) (m : ℕ) : ℝ :=
  (∑ n ∈ Finset.univ.filter (fun n : Fin T ↦ n.1 < cumBatch B m), boolToReal (st j n)) +
    ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ l.1 ≤ m), ξ (j, l)
/-- Private empirical mean of arm `j` at epoch `m` read from reward stack `st` and `ξ`. -/
noncomputable def stackEpochMean (B : ℕ → ℕ) (st : Fin K → Fin T → Bool)
    (ξ : Fin K × Fin T → ℝ) (j : Fin K) (m : ℕ) : ℝ :=
  stackEpochSum B st ξ j m / (cumBatch B m : ℝ)

private def finPrefixEmb {k : ℕ} (hk : k ≤ T) : Fin k ↪ Fin T :=
  ⟨fun u ↦ ⟨u.1, lt_of_lt_of_le u.2 hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
private lemma map_finPrefixEmb {k : ℕ} (hk : k ≤ T) :
    Finset.univ.map (finPrefixEmb hk) = Finset.univ.filter (fun n : Fin T ↦ n.1 < k) := by
  ext n; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, finPrefixEmb]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hn ↦ ⟨⟨n.1, hn⟩, rfl⟩⟩

/-- Canonical `Fin`-indexed sum representation of `stackEpochMean` whenever `cumBatch B m ≤ T`. -/
theorem stackEpochMean_eq_fin_sum {B : ℕ → ℕ} (hB : ∀ k, 0 < B k)
    (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ) (j : Fin K) {m : ℕ}
    (hm : cumBatch B m ≤ T) :
    stackEpochMean B st ξ j m =
      ((∑ n : Fin (cumBatch B m), boolToReal (st j ⟨n.1, lt_of_lt_of_le n.2 hm⟩)) +
        ∑ l : Fin (m + 1),
          ξ (j, ⟨l.1, lt_of_lt_of_le l.2 ((add_one_le_cumBatch hB m).trans hm)⟩)) /
        (cumBatch B m : ℝ) := by
  dsimp only [stackEpochMean, stackEpochSum]; congr 1; congr 1
  · rw [← map_finPrefixEmb hm, Finset.sum_map]; rfl
  · have hle : (Finset.univ.filter fun l : Fin T ↦ l.1 ≤ m) =
        Finset.univ.filter (fun l : Fin T ↦ l.1 < m + 1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rw [hle, ← map_finPrefixEmb ((add_one_le_cumBatch hB m).trans hm), Finset.sum_map]; rfl

/-- Stack-based action trajectory of `batchedDetPolicy` satisfies `FollowsBatchSchedule`. -/
theorem followsBatchSchedule_runStack_batchedDetPolicy [NeZero K] (B : ℕ → ℕ)
    (selectArm : (t : Fin T) → (Fin K → ℕ) → (Fin K → ℝ) → Fin K)
    (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool) :
    FollowsBatchSchedule B (((batchedDetPolicy B selectArm ξ).runStack st).1) :=
  followsBatchSchedule_run_batchedDetPolicy B selectArm ξ _
/-- Stack-based action trajectory of `dpKLUCBDet` satisfies `FollowsBatchSchedule`. -/
theorem followsBatchSchedule_runStack_dpKLUCBDet [NeZero K] (ε : ℝ) (B : ℕ → ℕ)
    (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool) :
    FollowsBatchSchedule B (((dpKLUCBDet ε B T ξ).runStack st).1) :=
  followsBatchSchedule_runStack_batchedDetPolicy B _ ξ st
/-- Stack-based action trajectory of `dpIMEDDet` satisfies `FollowsBatchSchedule`. -/
theorem followsBatchSchedule_runStack_dpIMEDDet [NeZero K] (ε : ℝ) (B : ℕ → ℕ)
    (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool) :
    FollowsBatchSchedule B (((dpIMEDDet ε B T ξ).runStack st).1) :=
  followsBatchSchedule_runStack_batchedDetPolicy B _ ξ st

/-- At any selection round `t` of `π.runStack st`, `algNoisySum` equals `stackEpochSum`. -/
theorem algNoisySum_runStack_eq_stackEpochSum [NeZero K] {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    {π : DeterministicPolicy K T} {st : Fin K → Fin T → Bool}
    (ha : FollowsBatchSchedule B (π.runStack st).1) (ξ : Fin K × Fin T → ℝ)
    {t : Fin T} (ht : isSelectionRound B (π.runStack st).1 t) (j : Fin K) :
    algNoisySum B (π.runStack st).1 (boolToReal ∘ (π.runStack st).2) ξ t j =
      stackEpochSum B st ξ j ((batchStateBefore B (π.runStack st).1 t.1).epoch j) := by
  set a := (π.runStack st).1; set b := (π.runStack st).2
  set m := (batchStateBefore B a t.1).epoch j
  dsimp only [algNoisySum, stackEpochSum]; congr 1
  set S := Finset.univ.filter fun s : Fin T ↦ s.1 < t.1 ∧ a s = j
  set N := Finset.univ.filter fun n : Fin T ↦ n.1 < cumBatch B m
  let φ : Fin T → Fin T := fun s ↦ ⟨pullCountBefore a s, pullCountBefore_lt a s⟩
  have hS_card : S.card = cumBatch B m := ha.card_lt_eq_cumBatch_of_isSelectionRound hB ht j
  have hnm_le : cumBatch B m ≤ T := (ha.cumBatch_epoch_lt_horizon_of_isSelectionRound hB ht j).le
  have hN_card : N.card = cumBatch B m := by
    rw [show N = _ from (map_finPrefixEmb hnm_le).symm, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hinj : Set.InjOn φ (S : Set (Fin T)) := fun s₁ hs₁ s₂ hs₂ hEq ↦
    injective_arm_pullCountBefore a
      (Prod.ext (((Finset.mem_filter.mp hs₁).2.2).trans (Finset.mem_filter.mp hs₂).2.2.symm) hEq)
  have hsub : S.image φ ⊆ N := fun n hn ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hst, has⟩ := (Finset.mem_filter.mp hs).2
    have hlt : pullCountBefore a s < S.card :=
      Finset.card_lt_card ⟨fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        lt_trans (Finset.mem_filter.mp hu).2.1 hst, ((Finset.mem_filter.mp hu).2.2).trans has⟩,
        fun hsub0 ↦ (lt_irrefl s) (Finset.mem_filter.mp (hsub0 hs)).2.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card ▸ hlt⟩
  have himg_eq : S.image φ = N :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hS_card, hN_card])
  rw [← himg_eq, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  dsimp only [Function.comp_apply, b, φ]; rw [π.runStack_snd_apply st s]
  change boolToReal (st (a s) ⟨pullCountBefore a s, pullCountBefore_lt a s⟩) = _
  rw [(Finset.mem_filter.mp hs).2.2]

/-- Stack-mean identity at selection rounds along `π.runStack st`. -/
theorem algPrivateMean_runStack_eq_stackEpochMean [NeZero K] {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    {π : DeterministicPolicy K T} {st : Fin K → Fin T → Bool}
    (ha : FollowsBatchSchedule B (π.runStack st).1) (ξ : Fin K × Fin T → ℝ)
    {t : Fin T} (ht : isSelectionRound B (π.runStack st).1 t) (j : Fin K) :
    algPrivateMean B (π.runStack st).1 (boolToReal ∘ (π.runStack st).2) ξ t j =
      stackEpochMean B st ξ j ((batchStateBefore B (π.runStack st).1 t.1).epoch j) := by
  dsimp only [algPrivateMean, stackEpochMean]
  rw [algNoisySum_runStack_eq_stackEpochSum hB ha ξ ht j]

/-- Selection-round arm choice identity on `runStack` for `batchedDetPolicy`. -/
theorem selectArm_runStack_eq [NeZero K] {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    (selectArm : (t : Fin T) → (Fin K → ℕ) → (Fin K → ℝ) → Fin K)
    (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool) {t : Fin T}
    (ht : isSelectionRound B (((batchedDetPolicy B selectArm ξ).runStack st).1) t) :
    ((batchedDetPolicy B selectArm ξ).runStack st).1 t =
      let ep := (batchStateBefore B (((batchedDetPolicy B selectArm ξ).runStack st).1) t.1).epoch
      selectArm t ep (fun j ↦ stackEpochMean B st ξ j (ep j)) := by
  have ha := followsBatchSchedule_runStack_batchedDetPolicy B selectArm ξ st
  have hμ : algPrivateMean B (((batchedDetPolicy B selectArm ξ).runStack st).1)
      (boolToReal ∘ ((batchedDetPolicy B selectArm ξ).runStack st).2) ξ t =
      fun j ↦ stackEpochMean B st ξ j
        ((batchStateBefore B (((batchedDetPolicy B selectArm ξ).runStack st).1) t.1).epoch j) :=
    funext fun j ↦ algPrivateMean_runStack_eq_stackEpochMean hB ha ξ ht j
  rw [(batchedDetPolicy B selectArm ξ).runStack_fst_apply st t,
    step_batchedDetPolicy_of_isSelectionRound B selectArm ξ _ ht, hμ]

/-- Batched pull-count upper bound along `(dpKLUCBDet ε B T ξ).runStack st`. -/
theorem pullCount_runStack_dpKLUCBDet_le [NeZero K] (ε : ℝ) {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool) (i : Fin K) :
    let a := ((dpKLUCBDet ε B T ξ).runStack st).1
    pullCount i a ≤ B 0 +
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i),
        B ((batchStateBefore B a t.1).epoch i + 1) :=
  (followsBatchSchedule_runStack_dpKLUCBDet ε B ξ st).pullCount_le_add_sum_isSelectionRound hB i
/-- At-most-once epoch selection along `(dpKLUCBDet ε B T ξ).runStack st`. -/
theorem card_isSelectionRound_dpKLUCBDet_le_one [NeZero K] (ε : ℝ) {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool)
    (i : Fin K) (m : ℕ) :
    let a := ((dpKLUCBDet ε B T ξ).runStack st).1
    (Finset.univ.filter fun t : Fin T ↦
      isSelectionRound B a t ∧ a t = i ∧ (batchStateBefore B a t.1).epoch i = m).card ≤ 1 :=
  (followsBatchSchedule_runStack_dpKLUCBDet ε B ξ st).card_isSelectionRound_epoch_le_one hB i m
/-- Selection optimality for `dpKLUCBDet` on `runStack`. -/
theorem klucbScore_le_of_runStack_dpKLUCBDet [NeZero K] (ε : ℝ) {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool)
    {t : Fin T} {i : Fin K}
    (ht : isSelectionRound B (((dpKLUCBDet ε B T ξ).runStack st).1) t)
    (hi : ((dpKLUCBDet ε B T ξ).runStack st).1 t = i) (j : Fin K) :
    let ep := (batchStateBefore B (((dpKLUCBDet ε B T ξ).runStack st).1) t.1).epoch
    klucbScore ε (stackEpochMean B st ξ j (ep j))
        (Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep j) : ℝ)) ≤
      klucbScore ε (stackEpochMean B st ξ i (ep i))
        (Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ)) := by
  intro ep
  have hsel : ((dpKLUCBDet ε B T ξ).runStack st).1 t =
      finArgmax (klucbArmScore ε B t.1 ep (fun k ↦ stackEpochMean B st ξ k (ep k))) :=
    selectArm_runStack_eq hB (klucbSelectArm ε B) ξ st ht
  have hi_eq : finArgmax (klucbArmScore ε B t.1 ep (fun k ↦ stackEpochMean B st ξ k (ep k))) = i :=
    hsel.symm.trans hi
  have hmax := le_finArgmax (klucbArmScore ε B t.1 ep (fun k ↦ stackEpochMean B st ξ k (ep k))) j
  rwa [hi_eq] at hmax
/-- Batched pull-count upper bound along `(dpIMEDDet ε B T ξ).runStack st`. -/
theorem pullCount_runStack_dpIMEDDet_le [NeZero K] (ε : ℝ) {B : ℕ → ℕ} (hB : ∀ m, 0 < B m)
    (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool) (i : Fin K) :
    let a := ((dpIMEDDet ε B T ξ).runStack st).1
    pullCount i a ≤ B 0 +
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i),
        B ((batchStateBefore B a t.1).epoch i + 1) :=
  (followsBatchSchedule_runStack_dpIMEDDet ε B ξ st).pullCount_le_add_sum_isSelectionRound hB i
/-- At-most-once epoch selection along `(dpIMEDDet ε B T ξ).runStack st`. -/
theorem card_isSelectionRound_dpIMEDDet_le_one [NeZero K] (ε : ℝ) {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool)
    (i : Fin K) (m : ℕ) :
    let a := ((dpIMEDDet ε B T ξ).runStack st).1
    (Finset.univ.filter fun t : Fin T ↦
      isSelectionRound B a t ∧ a t = i ∧ (batchStateBefore B a t.1).epoch i = m).card ≤ 1 :=
  (followsBatchSchedule_runStack_dpIMEDDet ε B ξ st).card_isSelectionRound_epoch_le_one hB i m
/-- Selection optimality for `dpIMEDDet` on `runStack`. -/
theorem imedArmScore_le_of_runStack_dpIMEDDet [NeZero K] (ε : ℝ) {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool)
    {t : Fin T} {i : Fin K}
    (ht : isSelectionRound B (((dpIMEDDet ε B T ξ).runStack st).1) t)
    (hi : ((dpIMEDDet ε B T ξ).runStack st).1 t = i) (j : Fin K) :
    let ep := (batchStateBefore B (((dpIMEDDet ε B T ξ).runStack st).1) t.1).epoch
    let μStack := fun k : Fin K ↦ stackEpochMean B st ξ k (ep k)
    imedArmScore ε B ep μStack i ≤ imedArmScore ε B ep μStack j := by
  intro ep μStack
  have hsel : ((dpIMEDDet ε B T ξ).runStack st).1 t = finArgmin (imedArmScore ε B ep μStack) :=
    selectArm_runStack_eq hB (imedSelectArm ε B) ξ st ht
  have hi_eq : finArgmin (imedArmScore ε B ep μStack) = i := hsel.symm.trans hi
  have hmin := finArgmin_le (imedArmScore ε B ep μStack) j
  rwa [hi_eq] at hmin
/-- Horizon logarithmic bound `imedArmScore ε B ep μStack i ≤ Real.log T` on `dpIMEDDet`. -/
theorem imedArmScore_le_log_of_runStack_dpIMEDDet [NeZero K] (ε : ℝ) {B : ℕ → ℕ}
    (hB : ∀ m, 0 < B m) (ξ : Fin K × Fin T → ℝ) (st : Fin K → Fin T → Bool)
    {t : Fin T} {i : Fin K}
    (ht : isSelectionRound B (((dpIMEDDet ε B T ξ).runStack st).1) t)
    (hi : ((dpIMEDDet ε B T ξ).runStack st).1 t = i) :
    let ep := (batchStateBefore B (((dpIMEDDet ε B T ξ).runStack st).1) t.1).epoch
    let μStack := fun k : Fin K ↦ stackEpochMean B st ξ k (ep k)
    imedArmScore ε B ep μStack i ≤ Real.log (T : ℝ) := by
  set ep := (batchStateBefore B (((dpIMEDDet ε B T ξ).runStack st).1) t.1).epoch
  set μStack := fun k : Fin K ↦ stackEpochMean B st ξ k (ep k)
  obtain ⟨i', _, hi'_eq⟩ := exists_imedArmScore_eq_log ε B ep μStack
  have hle := imedArmScore_le_of_runStack_dpIMEDDet ε hB ξ st ht hi i'
  have hpos : (0 : ℝ) < (cumBatch B (ep i') : ℝ) := Nat.cast_pos.mpr (cumBatch_pos hB _)
  have hlt : (cumBatch B (ep i') : ℝ) < (T : ℝ) :=
    Nat.cast_lt.mpr ((followsBatchSchedule_runStack_dpIMEDDet ε B ξ st)
      |>.cumBatch_epoch_lt_horizon_of_isSelectionRound hB ht i')
  exact hle.trans (hi'_eq.le.trans (Real.log_le_log hpos hlt.le))

private lemma comp_runStack_eq_sum_indicator [NeZero K] {Ω : Type*}
    (f : Ω → DeterministicPolicy K T) (st : Fin K → Fin T → Bool)
    (g : (Fin T → Fin K) × (Fin T → Bool) → ℝ) :
    (fun ξ : Ω ↦ g ((f ξ).runStack st)) =
      fun ξ : Ω ↦ ∑ h : (Fin T → Fin K) × (Fin T → Bool),
        ({ξ' : Ω | (f ξ').runStack st = h}).indicator (fun _ ↦ g h) ξ := by
  classical
  ext ξ
  rw [show (∑ h : (Fin T → Fin K) × (Fin T → Bool),
      ({ξ' : Ω | (f ξ').runStack st = h}).indicator (fun _ ↦ g h) ξ) =
    ∑ h, if (f ξ).runStack st = h then g h else 0 from Finset.sum_congr rfl fun h _ ↦ by
      by_cases hxh : (f ξ).runStack st = h <;> simp [hxh],
    Finset.sum_ite_eq Finset.univ ((f ξ).runStack st) g]; simp
/-- Measurability of any real-valued observable composed with `(f ξ).runStack st`. -/
theorem measurable_comp_runStack [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → DeterministicPolicy K T) (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r)
    (st : Fin K → Fin T → Bool) (g : (Fin T → Fin K) × (Fin T → Bool) → ℝ) :
    Measurable (fun ξ : Ω ↦ g ((f ξ).runStack st)) := by
  rw [comp_runStack_eq_sum_indicator f st g]
  exact Finset.measurable_sum Finset.univ fun h _ ↦
    measurable_const.indicator (measurableSet_runStack_eq f hf st h)
/-- Integrability of any real-valued observable composed with `(f ξ).runStack st`. -/
theorem integrable_comp_runStack [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → DeterministicPolicy K T)
    (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r)
    (st : Fin K → Fin T → Bool) (g : (Fin T → Fin K) × (Fin T → Bool) → ℝ) :
    Integrable (fun ξ : Ω ↦ g ((f ξ).runStack st)) P := by
  rw [comp_runStack_eq_sum_indicator f st g]
  exact integrable_finsetSum Finset.univ fun h _ ↦
    (integrable_const (g h)).indicator (measurableSet_runStack_eq f hf st h)
/-- Expected pulls of arm `a` under `dpKLUCBPolicy` over reward stacks and Laplace noise. -/
theorem expectedPulls_dpKLUCBPolicy_eq [NeZero K] {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℕ)
    (T : ℕ) (ν : BernoulliBandit K) (a : Fin K) :
    expectedPulls (dpKLUCBPolicy hε B T) ν a =
      ∑ st : Fin K → Fin T → Bool,
        (∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) *
          ∫ ξ, (pullCount a (((dpKLUCBDet ε B T ξ).runStack st).1) : ℝ)
            ∂(laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε)) := by
  have := isProb_laplacePi K T hε
  exact expectedPulls_ofRandomized_eq_sum_stack (laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε))
    (dpKLUCBDet ε B T) (measurable_step_dpKLUCBDet hε.le B) ν a
/-- Expected pulls of arm `a` under `dpIMEDPolicy` over reward stacks and Laplace noise. -/
theorem expectedPulls_dpIMEDPolicy_eq [NeZero K] {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℕ)
    (T : ℕ) (ν : BernoulliBandit K) (a : Fin K) :
    expectedPulls (dpIMEDPolicy hε B T) ν a =
      ∑ st : Fin K → Fin T → Bool,
        (∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) *
          ∫ ξ, (pullCount a (((dpIMEDDet ε B T ξ).runStack st).1) : ℝ)
            ∂(laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε)) := by
  have := isProb_laplacePi K T hε
  exact expectedPulls_ofRandomized_eq_sum_stack (laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε))
    (dpIMEDDet ε B T) (measurable_step_dpIMEDDet hε.le B) ν a

/-- Concrete non-vacuity witness on a two-armed Bernoulli bandit (`K = 2`, `T = 4`, `ε = 1`)
verifying dyadic geometric batches and simultaneous adaptive continual pure `1`-DP. -/
theorem exists_dpBanditPolicies_witness :
    ∃ (ν : BernoulliBandit 2) (πUCB πIMED : BanditPolicy 2 4),
      (∀ m : ℕ, geomBatchSize 1 (2 : ℝ) m = 2 ^ m) ∧
      IsAdaptiveContinualPureDPOn (Set.Icc 0 1) πUCB 1 ∧
      IsAdaptiveContinualPureDPOn (Set.Icc 0 1) πIMED 1 ∧
      0 < suboptimalityGap ν 1 ∧ 0 ≤ regret πUCB ν ∧ 0 ≤ regret πIMED ν := by
  let ν : BernoulliBandit 2 :=
    { μ := ![3 / 4, 1 / 4], μ_mem_Icc := fun i ↦ by fin_cases i <;> constructor <;> norm_num }
  have hB : ∀ m : ℕ, 0 < geomBatchSize 1 (2 : ℝ) m := geomBatchSize_pos one_pos one_lt_two
  refine ⟨ν, dpKLUCBPolicy one_pos (geomBatchSize 1 (2 : ℝ)) 4,
    dpIMEDPolicy one_pos (geomBatchSize 1 (2 : ℝ)) 4,
    fun m ↦ by simpa using geomBatchSize_natCast 1 (le_refl 2) m,
    isAdaptiveContinualPureDPOn_dpKLUCBPolicy one_pos _ hB 4,
    isAdaptiveContinualPureDPOn_dpIMEDPolicy one_pos _ hB 4, ?_,
    regret_nonneg _ ν, regret_nonneg _ ν⟩
  have hopt : (3 / 4 : ℝ) ≤ optimalMean ν := by simpa [ν] using le_optimalMean ν 0
  have hgap : suboptimalityGap ν 1 = optimalMean ν - 1 / 4 :=
    congrArg (optimalMean ν - ·) (by simp [ν] : ν.μ 1 = 1 / 4)
  linarith

end RunStackInvariants
end Papers.arxiv_2505_05613
