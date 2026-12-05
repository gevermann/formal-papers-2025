module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Taylan Alpay, "Logically
   Contractive Mappings: Fixed Points and Event-Indexed Rates", arXiv:2508.07059,
   https://arxiv.org/abs/2508.07059. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2508_07059.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Variable-Factor Logically Contractive Mappings and Convergence Criterion

Formalization of Section 4 of Faruk Alpay and Taylan Alpay, *Logically Contractive Mappings:
Fixed Points and Event-Indexed Rates* (`arXiv:2508.07059`): cumulative products
$\Lambda_k = \prod_{i=0}^k \lambda_i$, variable-factor logically contractive (VLC) mappings, the
first strict event $k_\ast$ and fixed point $z$, the VLC fixed-point
and rate theorem, the product–sum divergence criterion,
borderline/non-necessity witnesses, and three Section 4 errata.

## Main declarations

- `cumFactor`, `exists_cumFactor_lt_one_iff_exists_lam_lt_one`,
  `IsVariableLogicallyContractiveWith`, `IsVariableLogicallyContractive`.
- `IsVariableLogicallyContractiveWith.{firstStrictEvent,firstStrictEvent_min}`,
  `IsVariableLogicallyContractiveWith.{exists_cumFactor_lt_one_of_tendsto_zero,fixedPoint}`,
  `IsVariableLogicallyContractiveWith.{fixedPoint_isFixedPt,fixedPoint_unique}`,
  `IsVariableLogicallyContractiveWith.{dist_iterate_event_le,tendsto_iterate_of_tendsto_cumFactor}`,
  `IsVariableLogicallyContractiveWith.dist_iterate_le_of_bdd_gap`.
- `tendsto_cumFactor_zero_iff_tendsto_sum_neg_log`,
  `tendsto_cumFactor_zero_iff_not_summable_neg_log`,
  `tendsto_cumFactor_zero_iff_tsum_ennreal_neg_log_eq_top`.
- `exists_vlc_tendsto_iterate_not_tendsto_cumFactor_zero`,
  `exists_vlc_strict_tendsto_iterate_not_tendsto_cumFactor_zero`,
  `summable_neg_log_one_sub_inv_sq`, `half_le_cumFactor_one_sub_inv_sq`,
  `tendsto_cumFactor_one_sub_inv_sq`.
- `not_stepwise_of_isVariableLogicallyContractiveWith`,
  `exists_vlc_tendsto_zero_no_strict_stepwise_factors`,
  `exists_vlc_no_strict_event_no_fixedPt`, `cumFactor_one_sub_inv_sq_from_one_eq_zero`:
  Section 4 source-errata counterexamples.

## Source correspondence

- `\label{def:vlc}` (`faruk_alpay.tex:276-286`): `cumFactor`, `IsVariableLogicallyContractiveWith`,
  `IsVariableLogicallyContractive`, `IsVariableLogicallyContractiveWith.of_stepwise`,
  `not_stepwise_of_isVariableLogicallyContractiveWith`,
  `exists_vlc_tendsto_zero_no_strict_stepwise_factors`.
- Fixed point & `\label{thm:vlc}` (`faruk_alpay.tex:288-307`):
  `exists_cumFactor_lt_one_iff_exists_lam_lt_one`, `firstStrictEvent`, `firstStrictEvent_min`,
  `exists_cumFactor_lt_one_of_tendsto_zero`, `fixedPoint`, `fixedPoint_isFixedPt`,
  `fixedPoint_unique`, `dist_iterate_event_le`, `tendsto_iterate_of_tendsto_cumFactor`,
  `dist_iterate_le_of_bdd_gap`, `exists_vlc_no_strict_event_no_fixedPt`.
- `\label{lem:prod-sum}` (`faruk_alpay.tex:315-321`): `tendsto_cumFactor_zero_iff_*`.
- `\label{rem:borderline}` (`faruk_alpay.tex:323-326`):
  `exists_vlc_{,strict_}tendsto_iterate_not_tendsto_cumFactor_zero`,
  `summable_neg_log_one_sub_inv_sq`, `half_le_cumFactor_one_sub_inv_sq`,
  `tendsto_cumFactor_one_sub_inv_sq`, `cumFactor_one_sub_inv_sq_from_one_eq_zero`.

## Formalization Notes

1. `faruk_alpay.tex:281-285` (`\label{def:vlc}`, `arXiv:2508.07059`): stepwise contraction implies
   the cumulative form (`of_stepwise`), but the reverse fails for $T(x, y) = (y, x/2)$ on
   $\mathbb{R} \times \mathbb{R}$ with $n_k = k + 1$
   (`not_stepwise_of_isVariableLogicallyContractiveWith`); every stepwise factor sequence along
   $(n_k)$ must be identically $1$ (`exists_vlc_tendsto_zero_no_strict_stepwise_factors`).
2. `faruk_alpay.tex:288-292` (Fixed point for VLC, `arXiv:2508.07059`): $k_\ast$ requires
   $\exists k, \Lambda_k < 1$ ($\iff \exists k, \lambda_k < 1$); without it, $T(x) = x + 1$ with
   $\lambda_k \equiv 1$ is VLC with no fixed point (`exists_vlc_no_strict_event_no_fixedPt`).
3. `faruk_alpay.tex:325` (`\label{rem:borderline}`, `arXiv:2508.07059`): starting
   $\lambda_k = 1 - 1/k^2$ at $k = 1$ gives $\Lambda_k = 0$ for all $k$
   (`cumFactor_one_sub_inv_sq_from_one_eq_zero`); shifting to $k \ge 2$ yields
   $\Lambda_k \downarrow 1/2$ (`tendsto_cumFactor_one_sub_inv_sq`).
-/

public section

namespace Papers.arxiv_2508_07059

open Filter Function Set NNReal ENNReal Finset
open scoped Topology BigOperators

section CumulativeFactors

/-- Cumulative contraction factor product $\Lambda_k := \prod_{i=0}^{k} \lambda_i$ (corresponding
to $\prod_{i=1}^{k+1} \lambda_i$ in $1$-based indexing). -/
@[expose] def cumFactor (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (k + 1), lam i

/-- Definitional unfolding of `cumFactor`. -/
lemma cumFactor_def (lam : ℕ → ℝ) (k : ℕ) :
    cumFactor lam k = ∏ i ∈ Finset.range (k + 1), lam i :=
  rfl

/-- Base case `cumFactor lam 0 = lam 0`. -/
@[simp]
lemma cumFactor_zero (lam : ℕ → ℝ) : cumFactor lam 0 = lam 0 := by
  simp [cumFactor]

/-- Recursive step `cumFactor lam (k + 1) = cumFactor lam k * lam (k + 1)`. -/
@[simp]
lemma cumFactor_succ (lam : ℕ → ℝ) (k : ℕ) :
    cumFactor lam (k + 1) = cumFactor lam k * lam (k + 1) := by
  simp [cumFactor, Finset.prod_range_succ]

/-- Positivity of `cumFactor lam k` when every $\lambda_i > 0$. -/
lemma cumFactor_pos {lam : ℕ → ℝ} (hpos : ∀ i : ℕ, 0 < lam i) (k : ℕ) :
    0 < cumFactor lam k :=
  Finset.prod_pos fun i _ ↦ hpos i

/-- Upper bound `cumFactor lam k ≤ 1` when $\lambda_i \in (0, 1]$. -/
lemma cumFactor_le_one {lam : ℕ → ℝ} (hpos : ∀ i : ℕ, 0 < lam i)
    (hle : ∀ i : ℕ, lam i ≤ 1) (k : ℕ) :
    cumFactor lam k ≤ 1 := by
  induction k with
  | zero => simpa using hle 0
  | succ r ih =>
    rw [cumFactor_succ]
    nlinarith [cumFactor_pos hpos r, hle (r + 1)]

/-- Monotonicity (antitone) of `cumFactor lam` when $\lambda_i \in (0, 1]$. -/
lemma cumFactor_anti {lam : ℕ → ℝ} (hpos : ∀ i : ℕ, 0 < lam i)
    (hle : ∀ i : ℕ, lam i ≤ 1) :
    Antitone (cumFactor lam) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [cumFactor_succ]
  exact mul_le_of_le_one_right (cumFactor_pos hpos k).le (hle (k + 1))

/-- Exponential-logarithm identity $\Lambda_k = \exp\!\left(-\sum_{i=0}^k (-\ln \lambda_i)\right)$
for $\lambda_i > 0$. -/
lemma cumFactor_eq_exp_neg_sum {lam : ℕ → ℝ} (hpos : ∀ i : ℕ, 0 < lam i) (k : ℕ) :
    cumFactor lam k = Real.exp (- ∑ i ∈ Finset.range (k + 1), (-Real.log (lam i))) := by
  have hsum : - ∑ i ∈ Finset.range (k + 1), (-Real.log (lam i)) =
      ∑ i ∈ Finset.range (k + 1), Real.log (lam i) := by
    simp [Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Real.exp_log (hpos i)).symm

/-- For $(\lambda_i) \subset (0, 1]$, a strict cumulative contraction $\Lambda_k < 1$ occurs at
some index if and only if some individual factor satisfies $\lambda_k < 1$. -/
lemma exists_cumFactor_lt_one_iff_exists_lam_lt_one {lam : ℕ → ℝ}
    (hpos : ∀ i : ℕ, 0 < lam i) (hle : ∀ i : ℕ, lam i ≤ 1) :
    (∃ k : ℕ, cumFactor lam k < 1) ↔ ∃ k : ℕ, lam k < 1 := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hall
    push Not at hall
    have h1 : cumFactor lam k = 1 := Finset.prod_eq_one fun i _ ↦ le_antisymm (hle i) (hall i)
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    cases k with
    | zero => simpa using hk
    | succ r =>
      rw [cumFactor_succ]
      nlinarith [cumFactor_pos hpos r, cumFactor_le_one hpos hle r]

end CumulativeFactors

section VariableFactorDef

variable {X : Type*} [PseudoMetricSpace X]

/-- Witness-indexed variable-factor logical contractiveness:
$T : X \to X$ is nonexpansive ($\mathrm{Lip}(T) \le 1$) and there exist a strictly increasing
sequence $1 \le n_0 < n_1 < \cdots$ and factors $\lambda_k \in (0, 1]$ such that for all
$k \in \mathbb{N}$ and all $x, y \in X$,
$$d(T^{n_k} x, T^{n_k} y) \le \Lambda_k\, d(x, y), \qquad \Lambda_k = \prod_{i=0}^k \lambda_i.$$ -/
@[expose] def IsVariableLogicallyContractiveWith (T : X → X) (lam : ℕ → ℝ) (n : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, 0 < lam k ∧ lam k ≤ 1) ∧ StrictMono n ∧ 1 ≤ n 0 ∧ LipschitzWith 1 T ∧
    ∀ (k : ℕ) (x y : X), dist (T^[n k] x) (T^[n k] y) ≤ cumFactor lam k * dist x y

/-- A self-map $T : X \to X$ is *variable-factor logically contractive* (VLC)
if there exist $(\lambda_k)$ in $(0, 1]$ and strictly increasing positive event times $(n_k)$
witnessing `IsVariableLogicallyContractiveWith T lam n`. -/
@[expose] def IsVariableLogicallyContractive (T : X → X) : Prop :=
  ∃ lam n, IsVariableLogicallyContractiveWith T lam n

/-- Definitional unfolding of `IsVariableLogicallyContractive`. -/
lemma isVariableLogicallyContractive_def (T : X → X) :
    IsVariableLogicallyContractive T = ∃ lam n, IsVariableLogicallyContractiveWith T lam n :=
  rfl

/-- Unfolding equivalence for `IsVariableLogicallyContractive`. -/
@[simp]
lemma isVariableLogicallyContractive_iff {T : X → X} :
    IsVariableLogicallyContractive T ↔ ∃ lam n, IsVariableLogicallyContractiveWith T lam n :=
  Iff.rfl

namespace IsVariableLogicallyContractiveWith

variable {T : X → X} {lam : ℕ → ℝ} {n : ℕ → ℕ}

/-- Any witness `IsVariableLogicallyContractiveWith T lam n` implies
`IsVariableLogicallyContractive T`. -/
lemma isVariableLogicallyContractive (hT : IsVariableLogicallyContractiveWith T lam n) :
    IsVariableLogicallyContractive T :=
  ⟨lam, n, hT⟩

/-- Positivity of every factor $\lambda_k > 0$. -/
lemma lam_pos (hT : IsVariableLogicallyContractiveWith T lam n) (k : ℕ) : 0 < lam k :=
  (hT.1 k).1

/-- Upper bound $\lambda_k \le 1$. -/
lemma lam_le_one (hT : IsVariableLogicallyContractiveWith T lam n) (k : ℕ) : lam k ≤ 1 :=
  (hT.1 k).2

/-- Strict monotonicity of the event schedule. -/
lemma strictMono_events (hT : IsVariableLogicallyContractiveWith T lam n) : StrictMono n :=
  hT.2.1

/-- Positivity of the first event time $n_0 \ge 1$. -/
lemma one_le_first_event (hT : IsVariableLogicallyContractiveWith T lam n) : 1 ≤ n 0 :=
  hT.2.2.1

/-- Nonexpansiveness of $T$. -/
lemma nonexpansive (hT : IsVariableLogicallyContractiveWith T lam n) : LipschitzWith 1 T :=
  hT.2.2.2.1

/-- Nonexpansiveness of every iterate $T^{[m]}$. -/
lemma nonexpansive_iterate (hT : IsVariableLogicallyContractiveWith T lam n) (m : ℕ) :
    LipschitzWith 1 (T^[m]) := by
  simpa using hT.nonexpansive.iterate m

/-- Eventwise cumulative bound $d(T^{n_k} x, T^{n_k} y) \le \Lambda_k d(x, y)$. -/
lemma dist_event_le (hT : IsVariableLogicallyContractiveWith T lam n) (k : ℕ) (x y : X) :
    dist (T^[n k] x) (T^[n k] y) ≤ cumFactor lam k * dist x y :=
  hT.2.2.2.2 k x y

/-- Stepwise-to-cumulative constructor: if $T$ is nonexpansive,
$d(T^{n_0} x, T^{n_0} y) \le \lambda_0 d(x, y)$, and
$d(T^{n_{k+1}} x, T^{n_{k+1}} y) \le \lambda_{k+1} d(T^{n_k} x, T^{n_k} y)$, then $T$ is VLC with
factors $(\lambda_k)$ and schedule $(n_k)$. -/
lemma of_stepwise (hlam : ∀ k : ℕ, 0 < lam k ∧ lam k ≤ 1) (hn : StrictMono n) (hn0 : 1 ≤ n 0)
    (hnonexp : LipschitzWith 1 T)
    (h0 : ∀ x y : X, dist (T^[n 0] x) (T^[n 0] y) ≤ lam 0 * dist x y)
    (hstep : ∀ (k : ℕ) (x y : X),
      dist (T^[n (k + 1)] x) (T^[n (k + 1)] y) ≤ lam (k + 1) * dist (T^[n k] x) (T^[n k] y)) :
    IsVariableLogicallyContractiveWith T lam n := by
  refine ⟨hlam, hn, hn0, hnonexp, fun k x y ↦ ?_⟩
  induction k with
  | zero =>
    simpa [cumFactor_zero] using h0 x y
  | succ r ih =>
    rw [cumFactor_succ, mul_comm (cumFactor lam r) (lam (r + 1)), mul_assoc]
    exact (hstep r x y).trans (mul_le_mul_of_nonneg_left ih (hlam (r + 1)).1.le)

/-- Every logically contractive map is variable-factor logically contractive with constant
factors $\lambda_k \equiv \lambda$. -/
lemma of_isLogicallyContractiveWith {lam₀ : ℝ}
    (hT : IsLogicallyContractiveWith T lam₀ n) :
    IsVariableLogicallyContractiveWith T (fun _ ↦ lam₀) n := by
  refine ⟨fun _ ↦ ⟨hT.lam_pos, hT.lam_lt_one.le⟩, hT.strictMono_events,
    hT.one_le_first_event, hT.nonexpansive, fun k x y ↦ ?_⟩
  have hcum : cumFactor (fun _ ↦ lam₀) k = lam₀ ^ (k + 1) := by
    simp [cumFactor, Finset.prod_const, Finset.card_range]
  rw [hcum]
  exact (hT.lipschitzWith_event k).dist_le_mul x y

/-- First strict contraction event index $k_\ast := \min\{k \in \mathbb{N} : \Lambda_k < 1\}$
(Section 4). -/
noncomputable def firstStrictEvent
    (_hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) : ℕ := by
  classical
  exact Nat.find hk

/-- At $k_\ast$, the cumulative factor satisfies $\Lambda_{k_\ast} < 1$. -/
lemma cumFactor_firstStrictEvent_lt_one
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) :
    cumFactor lam (hT.firstStrictEvent hk) < 1 := by
  classical
  exact Nat.find_spec hk

/-- Minimality of $k_\ast$: for every $j < k_\ast$, the cumulative factor satisfies
$\Lambda_j = 1$. -/
lemma firstStrictEvent_min
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) {j : ℕ}
    (hj : j < hT.firstStrictEvent hk) :
    cumFactor lam j = 1 := by
  classical
  have hge : 1 ≤ cumFactor lam j := not_lt.mp (Nat.find_min hk hj)
  exact le_antisymm (cumFactor_le_one hT.lam_pos hT.lam_le_one j) hge

/-- If $\Lambda_k \to 0$, then a strict contraction event $\Lambda_k < 1$ exists. -/
lemma exists_cumFactor_lt_one_of_tendsto_zero
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hlim : Tendsto (cumFactor lam) atTop (𝓝 0)) :
    ∃ k : ℕ, cumFactor lam k < 1 := by
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  refine ⟨K, ?_⟩
  have hK0 := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (cumFactor_pos hT.lam_pos K)] at hK0
  linarith

end IsVariableLogicallyContractiveWith

end VariableFactorDef

section VariableFactorTheorem

variable {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
variable {T : Y → Y} {lam : ℕ → ℝ} {n : ℕ → ℕ}

namespace IsVariableLogicallyContractiveWith

omit [CompleteSpace Y] [Nonempty Y] in
/-- At $k_\ast$, the iterate $T^{[n_{k_\ast}]}$ is a Banach contraction. -/
lemma contractingWith_firstStrictEvent
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) :
    ContractingWith
      ⟨cumFactor lam (hT.firstStrictEvent hk), (cumFactor_pos hT.lam_pos _).le⟩
      (T^[n (hT.firstStrictEvent hk)]) := by
  refine ⟨NNReal.coe_lt_one.mp (hT.cumFactor_firstStrictEvent_lt_one hk), ?_⟩
  exact LipschitzWith.of_dist_le_mul fun x y ↦ hT.dist_event_le (hT.firstStrictEvent hk) x y

/-- The unique fixed point $z$ of a VLC mapping defined via the first strict event $k_\ast$
(Section 4). -/
noncomputable def fixedPoint
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) : Y :=
  (hT.contractingWith_firstStrictEvent hk).fixedPoint (T^[n (hT.firstStrictEvent hk)])

/-- Fixed-point property $T z = z$ for `hT.fixedPoint hk`. -/
theorem fixedPoint_isFixedPt
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) :
    IsFixedPt T (hT.fixedPoint hk) :=
  (hT.contractingWith_firstStrictEvent hk).isFixedPt_fixedPoint_iterate

/-- Uniqueness of the fixed point of $T$. -/
theorem fixedPoint_unique
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) {x : Y} (hx : IsFixedPt T x) :
    x = hT.fixedPoint hk :=
  (hT.contractingWith_firstStrictEvent hk).fixedPoint_unique'
    (hx.iterate (n (hT.firstStrictEvent hk)))
    ((hT.fixedPoint_isFixedPt hk).iterate (n (hT.firstStrictEvent hk)))

/-- Theorem 4.2(1): for all $x \in Y$ and $k \in \mathbb{N}$,
$d(T^{n_k} x, z) \le \Lambda_k d(x, z)$. -/
theorem dist_iterate_event_le
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) (x : Y) (k : ℕ) :
    dist (T^[n k] x) (hT.fixedPoint hk) ≤ cumFactor lam k * dist x (hT.fixedPoint hk) := by
  have hfix : T^[n k] (hT.fixedPoint hk) = hT.fixedPoint hk :=
    ((hT.fixedPoint_isFixedPt hk).iterate (n k)).eq
  calc
    dist (T^[n k] x) (hT.fixedPoint hk) =
        dist (T^[n k] x) (T^[n k] (hT.fixedPoint hk)) := by rw [hfix]
    _ ≤ cumFactor lam k * dist x (hT.fixedPoint hk) := hT.dist_event_le k x _

/-- Theorem 4.2(2): if $\Lambda_k \to 0$, then $T^m x \to z$ as $m \to \infty$
for every $x \in Y$. -/
theorem tendsto_iterate_of_tendsto_cumFactor
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hlim : Tendsto (cumFactor lam) atTop (𝓝 0)) (x : Y) :
    Tendsto (fun m ↦ T^[m] x) atTop
      (𝓝 (hT.fixedPoint (hT.exists_cumFactor_lt_one_of_tendsto_zero hlim))) := by
  set hk : ∃ k : ℕ, cumFactor lam k < 1 := hT.exists_cumFactor_lt_one_of_tendsto_zero hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hxz : dist x (hT.fixedPoint hk) = 0
  · refine ⟨0, fun m _ ↦ ?_⟩
    have hx : x = hT.fixedPoint hk := dist_eq_zero.mp hxz
    rw [hx, ((hT.fixedPoint_isFixedPt hk).iterate m).eq, dist_self]
    exact hε
  · have htend : Tendsto (fun k ↦ cumFactor lam k * dist x (hT.fixedPoint hk)) atTop (𝓝 0) := by
      simpa using hlim.mul_const (dist x (hT.fixedPoint hk))
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨n K, fun m hm ↦ ?_⟩
    have hsplit : T^[m] x = T^[m - n K] (T^[n K] x) := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hm]
    have hfix : T^[m - n K] (hT.fixedPoint hk) = hT.fixedPoint hk :=
      ((hT.fixedPoint_isFixedPt hk).iterate (m - n K)).eq
    have hnonexp : dist (T^[m] x) (hT.fixedPoint hk) ≤ dist (T^[n K] x) (hT.fixedPoint hk) := by
      have hstep := (hT.nonexpansive_iterate (m - n K)).dist_le_mul (T^[n K] x) (hT.fixedPoint hk)
      rw [NNReal.coe_one, one_mul, hfix, ← hsplit] at hstep
      exact hstep
    have hK0 : cumFactor lam K * dist x (hT.fixedPoint hk) < ε := by
      have := hK K le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (cumFactor_pos hT.lam_pos K).le dist_nonneg)] at this
      exact this
    exact (hnonexp.trans (hT.dist_iterate_event_le hk x K)).trans_lt hK0

/-- Theorem 4.2(3): if consecutive event gaps satisfy $n_{k+1} - n_k \le M$
for all $k$, then for all $x \in Y$ and all $m \ge n_0$,
$$d(T^m x, z) \le \Lambda_{\lfloor (m - n_0) / M \rfloor}\, d(x, z)$$
(corresponding to $\Lambda_{1 + \lfloor (m - n_1) / M \rfloor}$ in $1$-based indexing). -/
theorem dist_iterate_le_of_bdd_gap
    (hT : IsVariableLogicallyContractiveWith T lam n)
    (hk : ∃ k : ℕ, cumFactor lam k < 1) {M : ℕ}
    (hgap : ∀ k : ℕ, n (k + 1) - n k ≤ M) (x : Y) {m : ℕ} (hm : n 0 ≤ m) :
    dist (T^[m] x) (hT.fixedPoint hk) ≤
      cumFactor lam ((m - n 0) / M) * dist x (hT.fixedPoint hk) := by
  have hMpos : 0 < M := by
    have h01 : 1 ≤ n 1 - n 0 := Nat.sub_pos_of_lt (hT.strictMono_events Nat.zero_lt_one)
    exact lt_of_lt_of_le Nat.zero_lt_one (h01.trans (hgap 0))
  set q : ℕ := (m - n 0) / M
  have hnq : n q ≤ n 0 + q * M := by
    induction q with
    | zero => simp
    | succ r ih =>
      have hstep : n (r + 1) ≤ n r + M := Nat.sub_le_iff_le_add'.mp (hgap r)
      calc
        n (r + 1) ≤ n r + M := hstep
        _ ≤ (n 0 + r * M) + M := Nat.add_le_add_right ih M
        _ = n 0 + (r + 1) * M := by ring
  have hqm : n 0 + q * M ≤ m := by
    have hmul : q * M ≤ m - n 0 := Nat.div_mul_le_self (m - n 0) M
    omega
  have hnm : n q ≤ m := hnq.trans hqm
  have hsplit : T^[m] x = T^[m - n q] (T^[n q] x) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hnm]
  have hfix : T^[m - n q] (hT.fixedPoint hk) = hT.fixedPoint hk :=
    ((hT.fixedPoint_isFixedPt hk).iterate (m - n q)).eq
  have hnonexp : dist (T^[m] x) (hT.fixedPoint hk) ≤ dist (T^[n q] x) (hT.fixedPoint hk) := by
    have hstep := (hT.nonexpansive_iterate (m - n q)).dist_le_mul (T^[n q] x) (hT.fixedPoint hk)
    rw [NNReal.coe_one, one_mul, hfix, ← hsplit] at hstep
    exact hstep
  exact hnonexp.trans (hT.dist_iterate_event_le hk x q)

end IsVariableLogicallyContractiveWith

end VariableFactorTheorem

section ProdSumEquivalence

/-- Lemma 4.3, partial-sum divergence form: for
$(\lambda_k) \subset (0, 1]$, $\Lambda_k \to 0$ if and only if
$S_k := \sum_{i=0}^k (-\ln \lambda_i) \to +\infty$. -/
theorem tendsto_cumFactor_zero_iff_tendsto_sum_neg_log {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < lam k) :
    Tendsto (cumFactor lam) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), (-Real.log (lam i))) atTop atTop := by
  have heq : cumFactor lam =
      fun k ↦ Real.exp (- ∑ i ∈ Finset.range (k + 1), (-Real.log (lam i))) := by
    ext k
    exact cumFactor_eq_exp_neg_sum hpos k
  rw [heq]
  constructor
  · intro hlim
    rw [tendsto_atTop]
    intro B
    have hB : 0 < Real.exp (-B) := Real.exp_pos (-B)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) (Real.exp (-B)) hB
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    have hK0 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hK0
    have hlt := Real.log_lt_log (Real.exp_pos _) hK0
    rw [Real.log_exp, Real.log_exp] at hlt
    linarith
  · intro hlim
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlim)

/-- Lemma 4.3, non-summability form: for
$(\lambda_k) \subset (0, 1]$, $\Lambda_k \to 0$ if and only if
$\sum_{k=0}^\infty (-\ln \lambda_k)$ diverges (`¬ Summable`). -/
theorem tendsto_cumFactor_zero_iff_not_summable_neg_log {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < lam k) (hle : ∀ k : ℕ, lam k ≤ 1) :
    Tendsto (cumFactor lam) atTop (𝓝 0) ↔ ¬ Summable (fun k ↦ -Real.log (lam k)) := by
  rw [tendsto_cumFactor_zero_iff_tendsto_sum_neg_log hpos]
  have hnonneg : ∀ k : ℕ, 0 ≤ -Real.log (lam k) := fun k ↦
    neg_nonneg.mpr (Real.log_nonpos (hpos k).le (hle k))
  have hmono : Monotone (fun k ↦ ∑ i ∈ Finset.range (k + 1), (-Real.log (lam i))) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [Finset.sum_range_succ _ (k + 1)]
    linarith [hnonneg (k + 1)]
  constructor
  · intro htop hsum
    have hbd : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), (-Real.log (lam i)) ≤
        ∑' i, (-Real.log (lam i)) := fun k ↦
      hsum.sum_le_tsum (Finset.range (k + 1)) (fun i _ ↦ hnonneg i)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (tendsto_atTop.mp htop (∑' i, (-Real.log (lam i)) + 1))
    linarith [hK K le_rfl, hbd K]
  · intro hnsum
    have hunbdd : ∀ b : ℝ, ∃ a : ℕ,
        b ≤ ∑ i ∈ Finset.range (a + 1), (-Real.log (lam i)) := by
      intro b
      by_contra hall
      push Not at hall
      apply hnsum
      refine summable_of_sum_range_le (c := b) hnonneg fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · have h0 : 0 < b := lt_of_le_of_lt (hnonneg 0) (by simpa using hall 0)
        simp [h0.le]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        exact (hall k).le
    exact hmono.tendsto_atTop_atTop_iff.mpr hunbdd

/-- Lemma 4.3, extended-nonnegative series form: for
$(\lambda_k) \subset (0, 1]$, $\Lambda_k \to 0$ if and only if
$\sum_{k=0}^\infty \mathrm{ofReal}(-\ln \lambda_k) = \infty$. -/
theorem tendsto_cumFactor_zero_iff_tsum_ennreal_neg_log_eq_top {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < lam k) (hle : ∀ k : ℕ, lam k ≤ 1) :
    Tendsto (cumFactor lam) atTop (𝓝 0) ↔
      (∑' k : ℕ, ENNReal.ofReal (-Real.log (lam k))) = ∞ := by
  have hnonneg : ∀ k : ℕ, 0 ≤ -Real.log (lam k) := fun k ↦
    neg_nonneg.mpr (Real.log_nonpos (hpos k).le (hle k))
  let f : ℕ → ℝ≥0 := fun k ↦ ⟨-Real.log (lam k), hnonneg k⟩
  have hreal : (fun k : ℕ ↦ -Real.log (lam k)) = fun k : ℕ ↦ (f k : ℝ) := rfl
  have henn : (fun k : ℕ ↦ ENNReal.ofReal (-Real.log (lam k))) = fun k : ℕ ↦ (f k : ℝ≥0∞) := by
    ext k
    exact ENNReal.ofReal_eq_coe_nnreal (hnonneg k)
  have hiff := ENNReal.tsum_coe_ne_top_iff_summable_coe (f := f)
  rw [tendsto_cumFactor_zero_iff_not_summable_neg_log hpos hle, hreal, henn,
    ← hiff, not_not]

end ProdSumEquivalence

section BorderlineRemark

/-- Remark 4.4, part 1: the condition $\Lambda_k \to 0$ is not
necessary for convergence of $T^n x$ — e.g., $T(x) = \frac{1}{2} x$ on $\mathbb{R}$ is VLC with
$\lambda_k \equiv 1$ (so $\Lambda_k \equiv 1 \not\to 0$), yet $T^n x \to 0$ for every $x$. -/
theorem exists_vlc_tendsto_iterate_not_tendsto_cumFactor_zero :
    ∃ (T : ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ → ℕ),
      IsVariableLogicallyContractiveWith T lam n ∧
        ¬ Tendsto (cumFactor lam) atTop (𝓝 0) ∧
        ∀ x : ℝ, Tendsto (fun m ↦ T^[m] x) atTop (𝓝 0) := by
  refine ⟨fun x ↦ (1 / 2 : ℝ) * x, fun _ ↦ 1, fun k ↦ k + 1, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ ⟨zero_lt_one, le_rfl⟩, fun a b hab ↦ by dsimp only; omega, le_rfl, ?_,
      fun k x y ↦ ?_⟩
    · refine LipschitzWith.mk_one fun x y ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have habs : |(1 / 2 : ℝ) * x - (1 / 2 : ℝ) * y| = (1 / 2 : ℝ) * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
      linarith [abs_nonneg (x - y)]
    · have hcum : cumFactor (fun _ ↦ (1 : ℝ)) k = 1 := by simp [cumFactor]
      have hiter : ∀ (m : ℕ) (z : ℝ),
          ((fun u : ℝ ↦ (1 / 2 : ℝ) * u)^[m]) z = (1 / 2 : ℝ) ^ m * z := by
        intro m
        induction m with
        | zero => intro z; simp
        | succ j ih =>
          intro z
          rw [iterate_succ_apply', ih]
          ring
      rw [hcum, one_mul, Real.dist_eq, Real.dist_eq, hiter, hiter]
      have habs : |(1 / 2 : ℝ) ^ (k + 1) * x - (1 / 2 : ℝ) ^ (k + 1) * y| =
          (1 / 2 : ℝ) ^ (k + 1) * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      rw [habs]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  · intro hlim
    have hconst : cumFactor (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
      ext k; simp [cumFactor]
    rw [hconst] at hlim
    exact zero_ne_one (tendsto_nhds_unique hlim tendsto_const_nhds)
  · intro x
    have hiter : (fun m ↦ ((fun u : ℝ ↦ (1 / 2 : ℝ) * u)^[m]) x) =
        fun m ↦ (1 / 2 : ℝ) ^ m * x := by
      ext m
      induction m with
      | zero => simp
      | succ j ih => rw [iterate_succ_apply', ih]; ring
    rw [hiter]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const x

/-- Remark 4.4, part 2: for $\lambda_k = 1 - \frac{1}{(k + 2)^2}$
(corresponding to $1 - \frac{1}{k^2}$ for $k \ge 2$), the series $\sum_{k=0}^\infty -\ln \lambda_k$
converges and $\inf_k \Lambda_k > 0$. -/
theorem summable_neg_log_one_sub_inv_sq :
    Summable (fun k : ℕ ↦ -Real.log (1 - 1 / ((k : ℝ) + 2) ^ 2)) := by
  have hpos : ∀ k : ℕ, 0 < 1 - 1 / ((k : ℝ) + 2) ^ 2 := fun k ↦ by
    have hk2 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv : 1 / ((k : ℝ) + 2) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  have hnonneg : ∀ k : ℕ, 0 ≤ -Real.log (1 - 1 / ((k : ℝ) + 2) ^ 2) := fun k ↦ by
    refine neg_nonneg.mpr (Real.log_nonpos (hpos k).le ?_)
    have : 0 ≤ 1 / ((k : ℝ) + 2) ^ 2 := by positivity
    linarith
  have hdom : ∀ k : ℕ, -Real.log (1 - 1 / ((k : ℝ) + 2) ^ 2) ≤ 2 * (1 / ((k : ℝ) + 2) ^ 2) := by
    intro k
    set u : ℝ := 1 / ((k : ℝ) + 2) ^ 2
    have hu0 : 0 ≤ u := by positivity
    have hk2 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hu4 : u ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk2
    have hinv : 0 < (1 - u)⁻¹ := inv_pos.mpr (by linarith)
    have hlog := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at hlog
    have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      have hpos1 : 0 < 1 - u := by linarith
      rw [inv_eq_one_div, div_sub_one hpos1.ne', div_le_iff₀ hpos1]
      nlinarith
    linarith
  have hsum_sq : Summable (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 2) ^ 2)) := by
    have hbase : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hshift : Summable (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) ^ 2)) :=
      (_root_.summable_nat_add_iff 2).mpr hbase
    have hcast : (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 2) ^ 2)) =
        fun k : ℕ ↦ 2 * (1 / (((k + 2 : ℕ) : ℝ) ^ 2)) := by
      ext k; push_cast; ring
    rw [hcast]
    exact hshift.mul_left 2
  exact Summable.of_nonneg_of_le hnonneg hdom hsum_sq

private lemma cumFactor_one_sub_inv_sq_eq (m : ℕ) :
    cumFactor (fun i : ℕ ↦ 1 - 1 / ((i : ℝ) + 2) ^ 2) m =
      ((m : ℝ) + 3) / (2 * ((m : ℝ) + 2)) := by
  induction m with
  | zero => simp [cumFactor]; norm_num
  | succ r ih =>
    rw [cumFactor_succ, ih]
    have hr2 : ((r : ℝ) + 2) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hr3 : ((r : ℝ) + 3) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    push_cast; field_simp; ring

/-- Remark 4.4, part 3: for $\lambda_k = 1 - \frac{1}{(k + 2)^2}$,
the cumulative products $\Lambda_k = \prod_{i=0}^k \lambda_i$ stay bounded away from $0$:
$\Lambda_k \ge \frac{1}{2}$ for all $k \in \mathbb{N}$. -/
theorem half_le_cumFactor_one_sub_inv_sq (k : ℕ) :
    (1 / 2 : ℝ) ≤ cumFactor (fun i : ℕ ↦ 1 - 1 / ((i : ℝ) + 2) ^ 2) k := by
  rw [cumFactor_one_sub_inv_sq_eq k]
  have hk2 : 0 < 2 * ((k : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [div_le_div_iff₀ (by norm_num) hk2]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Exact limit for the shifted borderline sequence $\lambda_k = 1 - \frac{1}{(k + 2)^2}$:
$\Lambda_k \to \frac{1}{2}$ as $k \to \infty$. -/
theorem tendsto_cumFactor_one_sub_inv_sq :
    Tendsto (cumFactor (fun i : ℕ ↦ 1 - 1 / ((i : ℝ) + 2) ^ 2)) atTop (𝓝 (1 / 2)) := by
  have heq : cumFactor (fun i : ℕ ↦ 1 - 1 / ((i : ℝ) + 2) ^ 2) =
      fun m : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * ((m : ℝ) + 2)) := by
    ext m; rw [cumFactor_one_sub_inv_sq_eq m]
    have hm : ((m : ℝ) + 2) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    field_simp; ring
  rw [heq]
  have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 * ((m : ℝ) + 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.add h0

/-- Non-necessity of $\Lambda_k \to 0$ with a strict contraction event:
$T(x) = \frac{1}{2} x$ on $\mathbb{R}$ is VLC with $\lambda_i = 1 - \frac{1}{(i+2)^2}$ and
$n_k = k + 1$, giving $\Lambda_0 = \frac{3}{4} < 1$ and $\Lambda_k \to \frac{1}{2} \ne 0$, while
$T^m x \to 0$ for every $x \in \mathbb{R}$. -/
theorem exists_vlc_strict_tendsto_iterate_not_tendsto_cumFactor_zero :
    ∃ (T : ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ → ℕ),
      IsVariableLogicallyContractiveWith T lam n ∧
      (∃ k : ℕ, cumFactor lam k < 1) ∧
      ¬ Tendsto (cumFactor lam) atTop (𝓝 0) ∧
      ∀ x : ℝ, Tendsto (fun m ↦ T^[m] x) atTop (𝓝 0) := by
  let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let lam : ℕ → ℝ := fun i : ℕ ↦ 1 - 1 / ((i : ℝ) + 2) ^ 2
  have hiter : ∀ (m : ℕ) (z : ℝ), T^[m] z = (1 / 2 : ℝ) ^ m * z := fun m ↦ by
    induction m with
    | zero => intro z; simp [T]
    | succ j ih => intro z; rw [iterate_succ_apply', ih]; dsimp [T]; ring
  refine ⟨T, lam, fun k ↦ k + 1, ?_, ⟨0, by simp only [cumFactor_zero, lam]; norm_num⟩, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun a b hab ↦ by dsimp only; omega, le_rfl, ?_, fun k x y ↦ ?_⟩
    · have hi : (4 : ℝ) ≤ ((i : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
      have hinv : 1 / ((i : ℝ) + 2) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hi
      have hpos : 0 ≤ 1 / ((i : ℝ) + 2) ^ 2 := by positivity
      exact ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
    · refine LipschitzWith.mk_one fun x y ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]; dsimp [T]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]; linarith [abs_nonneg (x - y)]
    · rw [Real.dist_eq, Real.dist_eq, hiter, hiter, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (((pow_succ' (1 / 2 : ℝ) k).le.trans
        (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))).trans
        (half_le_cumFactor_one_sub_inv_sq k)) (abs_nonneg _)
  · exact fun hlim ↦ (by norm_num : (0 : ℝ) ≠ 1 / 2)
      (tendsto_nhds_unique hlim tendsto_cumFactor_one_sub_inv_sq)
  · intro x
    rw [show (fun m ↦ T^[m] x) = fun m ↦ (1 / 2 : ℝ) ^ m * x from funext fun m ↦ hiter m x]
    simpa using (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const x

/-- Starting the borderline sequence $\lambda_k = 1 - \frac{1}{k^2}$ at $k = 1$ yields
$\lambda_1 = 0$ and hence $\Lambda_k = 0$ for every $k$. -/
theorem cumFactor_one_sub_inv_sq_from_one_eq_zero (k : ℕ) :
    cumFactor (fun i : ℕ ↦ 1 - 1 / ((i : ℝ) + 1) ^ 2) k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by norm_num)

end BorderlineRemark

section SectionFourErrata

private noncomputable def shiftHalfMap (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1 / 2)

private noncomputable def altHalfFactor (k : ℕ) : ℝ := if Even k then 1 else 1 / 2

private lemma shiftHalfMap_iterate_even (j : ℕ) (p : ℝ × ℝ) :
    shiftHalfMap^[2 * j] p = (p.1 / 2 ^ j, p.2 / 2 ^ j) := by
  induction j with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, iterate_succ_apply', iterate_succ_apply', ih]
    simp only [shiftHalfMap, pow_succ, div_div]

private lemma shiftHalfMap_iterate_odd (j : ℕ) (p : ℝ × ℝ) :
    shiftHalfMap^[2 * j + 1] p = (p.2 / 2 ^ j, p.1 / 2 ^ (j + 1)) := by
  rw [iterate_succ_apply', shiftHalfMap_iterate_even]; simp only [shiftHalfMap, pow_succ, div_div]

private lemma cumFactor_altHalfFactor (k : ℕ) :
    cumFactor altHalfFactor k = (1 / 2 : ℝ) ^ ((k + 1) / 2) := by
  induction k with
  | zero => simp [cumFactor_zero, altHalfFactor]
  | succ r ih =>
    rw [cumFactor_succ, ih]
    by_cases hr : Even (r + 1)
    · have hdiv : (r + 1 + 1) / 2 = (r + 1) / 2 := by obtain ⟨m, hm⟩ := hr; omega
      simp [altHalfFactor, hr, hdiv]
    · have hdiv : (r + 1 + 1) / 2 = (r + 1) / 2 + 1 := by rw [Nat.even_iff] at hr; omega
      simp [altHalfFactor, hr, hdiv, pow_succ]

private lemma abs_div_two_pow_sub (a b : ℝ) (j : ℕ) :
    |a / 2 ^ j - b / 2 ^ j| = (1 / 2 : ℝ) ^ j * |a - b| := by
  rw [← _root_.sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j),
    one_div, inv_pow, div_eq_inv_mul]

private lemma shiftHalfMap_isVLC :
    IsVariableLogicallyContractiveWith shiftHalfMap altHalfFactor (fun k ↦ k + 1) := by
  refine ⟨fun k ↦ ?_, fun a b hab ↦ by dsimp only; omega, le_rfl, ?_, fun k p q ↦ ?_⟩
  · by_cases hk : Even k <;> simp [altHalfFactor, hk]; norm_num
  · refine LipschitzWith.mk_one fun p q ↦ ?_
    rw [Prod.dist_eq, Prod.dist_eq]; simp only [shiftHalfMap, Real.dist_eq]
    have h1 := abs_div_two_pow_sub p.1 q.1 1; simp only [pow_one] at h1
    exact max_le (le_max_right _ _) ((by linarith [abs_nonneg (p.1 - q.1)] :
      |p.1 / 2 - q.1 / 2| ≤ |p.1 - q.1|).trans (le_max_left _ _))
  · dsimp only; rw [cumFactor_altHalfFactor, Prod.dist_eq, Prod.dist_eq]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j + 1 = 2 * j + 1 by omega, show (2 * j + 1) / 2 = j by omega,
        shiftHalfMap_iterate_odd, shiftHalfMap_iterate_odd]
      simp only [Real.dist_eq, abs_div_two_pow_sub]
      exact max_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
        ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_succ j) : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ j) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, show (2 * (j + 1)) / 2 = j + 1 by omega,
        shiftHalfMap_iterate_even, shiftHalfMap_iterate_even]
      simp only [Real.dist_eq, abs_div_two_pow_sub]
      exact (mul_max_of_nonneg _ _ (by positivity)).ge

private lemma tendsto_cumFactor_altHalfFactor :
    Tendsto (cumFactor altHalfFactor) atTop (𝓝 0) :=
  (show cumFactor altHalfFactor = fun k : ℕ ↦ (1 / 2 : ℝ) ^ ((k + 1) / 2) from
    funext cumFactor_altHalfFactor) ▸
    (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩)

/-- Counterexample to the claimed equivalence between the cumulative and stepwise formulations in
`\label{def:vlc}`: the cumulative VLC property with $\Lambda_k \to 0$ does not imply the stepwise
inequality $d(T^{n_{k+1}} x, T^{n_{k+1}} y) \le \lambda_{k+1} d(T^{n_k} x, T^{n_k} y)$. -/
theorem not_stepwise_of_isVariableLogicallyContractiveWith :
    ∃ (T : ℝ × ℝ → ℝ × ℝ) (lam : ℕ → ℝ) (n : ℕ → ℕ),
      IsVariableLogicallyContractiveWith T lam n ∧
      Tendsto (cumFactor lam) atTop (𝓝 0) ∧
      ∃ (k : ℕ) (x y : ℝ × ℝ),
        lam (k + 1) * dist (T^[n k] x) (T^[n k] y) <
          dist (T^[n (k + 1)] x) (T^[n (k + 1)] y) := by
  refine ⟨shiftHalfMap, altHalfFactor, fun k ↦ k + 1, shiftHalfMap_isVLC,
    tendsto_cumFactor_altHalfFactor, 0, (1, 0), (0, 0), ?_⟩
  have hnotEven : ¬ Even (1 : ℕ) := by decide
  simp [altHalfFactor, hnotEven, shiftHalfMap, Prod.dist_eq]; norm_num

/-- Strengthened refutation of the stepwise equivalence in `\label{def:vlc}` and non-degenerate
joint-hypothesis witness for `\label{thm:vlc}`: $T(x, y) = (y, x/2)$ on $\mathbb{R} \times
\mathbb{R}$ is not a Banach contraction, satisfies VLC along $n_k = k + 1$ with $\Lambda_k \to 0$
and consecutive gap bound $M = 1$, yet every stepwise factor sequence $(\lambda'_k)$ along
$(n_k)$ must be identically $1$. -/
theorem exists_vlc_tendsto_zero_no_strict_stepwise_factors :
    ∃ (T : ℝ × ℝ → ℝ × ℝ) (lam : ℕ → ℝ) (n : ℕ → ℕ),
      (∀ K : ℝ≥0, ¬ ContractingWith K T) ∧
      IsVariableLogicallyContractiveWith T lam n ∧
      Tendsto (cumFactor lam) atTop (𝓝 0) ∧
      (∀ k : ℕ, n (k + 1) - n k ≤ 1) ∧
      ∀ lam' : ℕ → ℝ,
        (∀ k : ℕ, 0 < lam' k ∧ lam' k ≤ 1) →
        (∀ x y : ℝ × ℝ, dist (T^[n 0] x) (T^[n 0] y) ≤ lam' 0 * dist x y) →
        (∀ (k : ℕ) (x y : ℝ × ℝ),
          dist (T^[n (k + 1)] x) (T^[n (k + 1)] y) ≤
            lam' (k + 1) * dist (T^[n k] x) (T^[n k] y)) →
        ∀ k : ℕ, lam' k = 1 := by
  refine ⟨shiftHalfMap, altHalfFactor, fun k ↦ k + 1, ?_, shiftHalfMap_isVLC,
    tendsto_cumFactor_altHalfFactor, fun _ ↦ by dsimp only; omega, ?_⟩
  · intro K hK
    have hdist : (1 : ℝ≥0) ≤ K := by
      simpa [shiftHalfMap, Prod.dist_eq] using hK.2.dist_le_mul (0, 1) (0, 0)
    exact not_le_of_gt hK.1 hdist
  · intro lam' hlam' h0 hstep k
    cases k with
    | zero =>
      have h : (1 : ℝ) ≤ lam' 0 := by simpa [shiftHalfMap, Prod.dist_eq] using h0 (0, 1) (0, 0)
      exact le_antisymm (hlam' 0).2 h
    | succ m =>
      rcases Nat.even_or_odd m with ⟨j, hm⟩ | ⟨j, rfl⟩
      · obtain rfl : m = 2 * j := by omega
        have h := hstep (2 * j) (1, 0) (0, 0); dsimp only at h
        have hpos : (0 : ℝ) < 1 / 2 ^ (j + 1) := by positivity
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, shiftHalfMap_iterate_even,
          shiftHalfMap_iterate_even, shiftHalfMap_iterate_odd, shiftHalfMap_iterate_odd] at h
        simp only [Prod.dist_eq, Real.dist_eq, zero_div, sub_zero, abs_zero, abs_of_pos hpos,
          max_eq_right hpos.le, max_eq_left hpos.le] at h
        exact le_antisymm (hlam' (2 * j + 1)).2 (by nlinarith)
      · have h := hstep (2 * j + 1) (0, 1) (0, 0); dsimp only at h
        have hpos : (0 : ℝ) < 1 / 2 ^ (j + 1) := by positivity
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, shiftHalfMap_iterate_odd,
          shiftHalfMap_iterate_odd, shiftHalfMap_iterate_even, shiftHalfMap_iterate_even] at h
        simp only [Prod.dist_eq, Real.dist_eq, zero_div, sub_zero, abs_zero, abs_of_pos hpos,
          max_eq_right hpos.le, max_eq_left hpos.le] at h
        have hge : 1 ≤ lam' (2 * j + 1 + 1) := by
          rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
          exact le_of_mul_le_mul_right (by simpa using h) hpos
        exact le_antisymm (hlam' (2 * j + 1 + 1)).2 hge

/-- Counterexample showing that existence of a strict event $\exists k, \Lambda_k < 1$ is needed
to define $k_\ast$ and obtain a fixed point for a VLC mapping: $T(x) = x + 1$ on $\mathbb{R}$ is
VLC with $\lambda_k \equiv 1$ and $n_k = k + 1$, yet has no fixed point. -/
theorem exists_vlc_no_strict_event_no_fixedPt :
    ∃ (T : ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ → ℕ),
      IsVariableLogicallyContractiveWith T lam n ∧
      (∀ k : ℕ, cumFactor lam k = 1) ∧
      (∀ x : ℝ, ¬ IsFixedPt T x) := by
  let T : ℝ → ℝ := fun x ↦ x + 1
  have hiter : ∀ (m : ℕ) (x : ℝ), T^[m] x = x + m := fun m ↦ by
    induction m with
    | zero => intro x; simp [T]
    | succ r ih => intro x; rw [iterate_succ_apply', ih]; dsimp [T]; push_cast; ring
  exact ⟨T, fun _ ↦ 1, fun k ↦ k + 1,
    ⟨fun _ ↦ ⟨zero_lt_one, le_rfl⟩, fun a b hab ↦ by dsimp only; omega, le_rfl,
      LipschitzWith.mk_one fun x y ↦ by simp [T, Real.dist_eq],
      fun k x y ↦ by simp [cumFactor, hiter, Real.dist_eq]⟩,
    fun k ↦ by simp [cumFactor], fun x hx ↦ by change x + 1 = x at hx; linarith⟩

end SectionFourErrata

end Papers.arxiv_2508_07059
