module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Distribution of
   $\theta-$powers and their sums", arXiv:2503.15789, https://arxiv.org/abs/2503.15789. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15789.TwoPowerGaps
public import Papers.arxiv_2503_15789.MetricPowerEstimates
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Papers.arxiv_2503_15789.ExceptionalExponents
import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Counterexamples to Intermediate Proof Steps

This module provides explicit, formally verified counterexamples on genuine mathematical carriers
(satisfying every standing and local assumption of the source) for three intermediate proof steps
in Siddharth Iyer, *Distribution of $\theta$-powers and their sums* (`arXiv:2503.15789v1`, 2025),
established under standard Lean axioms.

## Main declarations

* `counterexample_upperPowApprox_sub_lt_one`: counterexample with $\theta = 2$, $x = 65/16$, and
  remainder $y = 1/16 \in (0, 1)$ where $f_{+,2}(y) - y > 2 y^{1 - 1/2}$.
* `counterexample_upperPowApprox_sub_gt_one`: counterexample with $\theta = 2$, $x = 521/100$, and
  remainder $y = 121/100 > 1$ where $f_{+,2}(y) - y > 2 y^{1 - 1/2}$.
* `counterexample_explicit_two_le_gap_constant`: counterexample with $\theta = 10$ and $x = 3$
  where $f_{+,10}(x - f_{-,10}(x)) + f_{-,10}(x)$ exceeds
  $x + 10^{2 - 1/10} x^{1 - 2/10 + 1/10^2}$.
* `unboundedSummableWeight`, `unboundedSummableWeight_def`, `counterexample_wlog_weight_le_one`:
  nonnegative weight $\rho$ with $\sum_{m \ge 1} \rho(m)/m < \infty$ that is unbounded (hence not
  dominated by any weight satisfying $\rho' \le 1$).
* `counterexample_approxExponentSet_cover_arbitrarily_large_m`: for fixed $0 < \gamma < \Upsilon$
  and $\rho(n) = 1/n$ satisfying all standing hypotheses, arbitrarily large $m$ and
  $\omega \in P_1(m)$ satisfying the $\pm 1/\log m$ shift inequalities still admit
  $\theta \in U(\omega)$ outside $\bigcup_{h=1}^{g(\omega)}
  [d(h, \omega) - u_-(h, \omega), d(h, \omega) + u_+(h, \omega)]$.

## Source correspondence

`main.tex` (`arXiv:2503.15789v1`):

* Section 4.2 (lines 742–750): `counterexample_upperPowApprox_sub_lt_one`,
  `counterexample_upperPowApprox_sub_gt_one`, `counterexample_explicit_two_le_gap_constant`.
* Section 5 (line 771): `unboundedSummableWeight`, `counterexample_wlog_weight_le_one`.
* Section 5, Lemma `\ref{Measureinequality1}` (line 897):
  `counterexample_approxExponentSet_cover_arbitrarily_large_m`.

## Formalization Notes

* In Section 4.2 (lines 742–750), the ceiling-power remainder inequality
  $f_{+,\theta}(y) - y \le \theta y^{1 - 1/\theta}$ (and the resulting explicit constant
  $\theta^{2 - 1/\theta}$) can fail both when $0 < y < 1$ and when $y > 1$, as shown at
  $(\theta, x) = (2, 65/16)$, $(2, 521/100)$, and $(10, 3)$.
* In Section 5 (line 771), the reduction of a general nonnegative weight satisfying
  $\sum_{m=1}^{\infty} \rho(m)/m < \infty$ to $0 < \rho(\cdot) \le 1$ is not generally valid by
  pointwise domination, since $\rho(4^r) = 2^r$ ($r \ge 1$, zero elsewhere) is unbounded while
  $\sum_{m=1}^{\infty} \rho(m)/m = 1 < \infty$.
* In Section 5, Lemma `\ref{Measureinequality1}` (line 897), the interval union centered on
  $D(\omega) \subseteq [\gamma, \Upsilon]$ can miss points of $U(\omega)$ near the boundary
  endpoints $\gamma$ or $\Upsilon$ whose nearest integer lies outside
  $[f_\gamma(\omega), f_\Upsilon(\omega)]$, for arbitrarily large $m$ even when all shift bounds
  hold on $[\gamma, \Upsilon]$.
-/

public section

namespace Papers.arxiv_2503_15789

/-! ### Ceiling-power remainder and explicit gap-constant counterexamples -/

private lemma rpow_inv_eq_of_pow_eq {n : ℕ} (hn : n ≠ 0) {a b : ℝ} (hb : 0 ≤ b)
    (h : b ^ n = a) : a ^ (1 / (n : ℝ)) = b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← h, ← Real.rpow_natCast b n, ← Real.rpow_mul hb, mul_one_div_cancel hn_pos.ne',
    Real.rpow_one]

private lemma natFloor_rpow_inv_eq {n k : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (hlo : (k : ℝ) ^ n ≤ x) (hhi : x < ((k + 1 : ℕ) : ℝ) ^ n) :
    ⌊x ^ (1 / (n : ℝ))⌋₊ = k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hk_le : (k : ℝ) ≤ x ^ (1 / (n : ℝ)) := by
    rw [← rpow_inv_eq_of_pow_eq hn (Nat.cast_nonneg k) rfl]
    exact Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k) n) hlo hinv_pos.le
  have hx_lt : x ^ (1 / (n : ℝ)) < (k : ℝ) + 1 := by
    have h1 := Real.rpow_lt_rpow hx hhi hinv_pos
    rw [rpow_inv_eq_of_pow_eq hn (Nat.cast_nonneg (k + 1)) rfl, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  exact (Nat.floor_eq_iff (Real.rpow_nonneg hx _)).mpr ⟨hk_le, hx_lt⟩

private lemma natCeil_rpow_inv_eq {n k : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (hlo : (k : ℝ) ^ n < x) (hhi : x ≤ ((k + 1 : ℕ) : ℝ) ^ n) :
    ⌈x ^ (1 / (n : ℝ))⌉₊ = k + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hk_lt : (k : ℝ) < x ^ (1 / (n : ℝ)) := by
    have h1 := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg k) n) hlo hinv_pos
    rwa [rpow_inv_eq_of_pow_eq hn (Nat.cast_nonneg k) rfl] at h1
  have hx_le : x ^ (1 / (n : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [← rpow_inv_eq_of_pow_eq hn (Nat.cast_nonneg (k + 1)) rfl]
    exact Real.rpow_le_rpow hx hhi hinv_pos.le
  exact (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr ⟨by simpa using hk_lt, hx_le⟩

/-- Counterexample with $0 < y < 1$: for $\theta = 2$ and $x = 65/16 \ge 2$, the remainder
$y = x - f_{-,2}(x)$ equals $1/16$ and satisfies $2 y^{1 - 1/2} < f_{+,2}(y) - y$. -/
theorem counterexample_upperPowApprox_sub_lt_one :
    let x : ℝ := 65 / 16
    let y : ℝ := x - lowerPowApprox 2 x
    (2 : ℝ) ≤ x ∧ y = 1 / 16 ∧ 0 < y ∧ y < 1 ∧
      (2 : ℝ) * y ^ (1 - 1 / (2 : ℝ)) < upperPowApprox 2 y - y := by
  intro x y
  have hfloor : ⌊x ^ (1 / (2 : ℝ))⌋₊ = 2 := by
    simpa using natFloor_rpow_inv_eq (n := 2) (k := 2) (by decide) (x := x)
      (by dsimp [x]; norm_num) (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
  have hlow : lowerPowApprox 2 x = 4 := by rw [lowerPowApprox_def, hfloor]; norm_num
  have hy : y = 1 / 16 := by dsimp only [y, x]; rw [hlow]; norm_num
  have hy_sqrt : y ^ (1 / (2 : ℝ)) = 1 / 4 := by
    rw [hy]
    simpa using rpow_inv_eq_of_pow_eq (n := 2) (by decide) (a := (1 / 16 : ℝ)) (b := 1 / 4)
      (by norm_num) (by norm_num)
  have hceil : ⌈y ^ (1 / (2 : ℝ))⌉₊ = 1 := by
    rw [hy_sqrt]; exact (Nat.ceil_eq_iff one_ne_zero).mpr (by norm_num)
  have hupp : upperPowApprox 2 y = 1 := by rw [upperPowApprox_def, hceil]; norm_num
  refine ⟨by dsimp [x]; norm_num, hy, by linarith, by linarith, ?_⟩
  rw [hupp, show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num, hy_sqrt, hy]; norm_num

/-- Counterexample with $y > 1$: for $\theta = 2$ and $x = 521/100 \ge 2$, the remainder
$y = x - f_{-,2}(x)$ equals $121/100$ and satisfies $2 y^{1 - 1/2} < f_{+,2}(y) - y$. -/
theorem counterexample_upperPowApprox_sub_gt_one :
    let x : ℝ := 521 / 100
    let y : ℝ := x - lowerPowApprox 2 x
    (2 : ℝ) ≤ x ∧ y = 121 / 100 ∧ 1 < y ∧
      (2 : ℝ) * y ^ (1 - 1 / (2 : ℝ)) < upperPowApprox 2 y - y := by
  intro x y
  have hfloor : ⌊x ^ (1 / (2 : ℝ))⌋₊ = 2 := by
    simpa using natFloor_rpow_inv_eq (n := 2) (k := 2) (by decide) (x := x)
      (by dsimp [x]; norm_num) (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
  have hlow : lowerPowApprox 2 x = 4 := by rw [lowerPowApprox_def, hfloor]; norm_num
  have hy : y = 121 / 100 := by dsimp only [y, x]; rw [hlow]; norm_num
  have hy_sqrt : y ^ (1 / (2 : ℝ)) = 11 / 10 := by
    rw [hy]
    simpa using rpow_inv_eq_of_pow_eq (n := 2) (by decide) (a := (121 / 100 : ℝ)) (b := 11 / 10)
      (by norm_num) (by norm_num)
  have hceil : ⌈y ^ (1 / (2 : ℝ))⌉₊ = 2 := by
    rw [hy_sqrt]; exact (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  have hupp : upperPowApprox 2 y = 4 := by rw [upperPowApprox_def, hceil]; norm_num
  refine ⟨by dsimp [x]; norm_num, hy, by linarith, ?_⟩
  rw [hupp, show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num, hy_sqrt, hy]; norm_num

/-- Counterexample for the explicit constant $\theta^{2 - 1/\theta}$: for $\theta = 10$ and
$x = 3 \ge 2$, the remainder $y = x - f_{-,10}(x)$ equals $2$ and
$x + 10^{2 - 1/10} x^{1 - 2/10 + 1/10^2} < f_{+,10}(y) + f_{-,10}(x)$. -/
theorem counterexample_explicit_two_le_gap_constant :
    let x : ℝ := 3
    let y : ℝ := x - lowerPowApprox 10 x
    (2 : ℝ) ≤ x ∧ y = 2 ∧
      x + (10 : ℝ) ^ (2 - 1 / (10 : ℝ)) *
        x ^ (1 - 2 / (10 : ℝ) + 1 / (10 : ℝ) ^ 2) <
        upperPowApprox 10 y + lowerPowApprox 10 x := by
  intro x y
  have hfloor : ⌊x ^ (1 / (10 : ℝ))⌋₊ = 1 := by
    simpa using natFloor_rpow_inv_eq (n := 10) (k := 1) (by decide) (x := x)
      (by dsimp [x]; norm_num) (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
  have hlow : lowerPowApprox 10 x = 1 := by rw [lowerPowApprox_def, hfloor]; norm_num
  have hy : y = 2 := by dsimp only [y, x]; rw [hlow]; norm_num
  have hceil : ⌈y ^ (1 / (10 : ℝ))⌉₊ = 2 := by
    simpa using natCeil_rpow_inv_eq (n := 10) (k := 1) (by decide) (x := y)
      (by rw [hy]; norm_num) (by rw [hy]; norm_num) (by rw [hy]; norm_num)
  have hupp : upperPowApprox 10 y = 1024 := by rw [upperPowApprox_def, hceil]; norm_num
  refine ⟨by dsimp [x]; norm_num, hy, ?_⟩
  have h10 : (10 : ℝ) ^ (2 - 1 / (10 : ℝ)) ≤ 100 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
      (by norm_num : 2 - 1 / (10 : ℝ) ≤ (2 : ℝ))).trans (by norm_num)
  have h3 : x ^ (1 - 2 / (10 : ℝ) + 1 / (10 : ℝ) ^ 2) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by dsimp [x]; norm_num : (1 : ℝ) ≤ x)
      (by norm_num : 1 - 2 / (10 : ℝ) + 1 / (10 : ℝ) ^ 2 ≤ (1 : ℝ))).trans
      (by dsimp [x]; norm_num)
  have h3_nonneg : 0 ≤ x ^ (1 - 2 / (10 : ℝ) + 1 / (10 : ℝ) ^ 2) :=
    Real.rpow_nonneg (by dsimp [x]; norm_num) _
  rw [hupp, hlow]; dsimp only [x]; nlinarith

/-! ### Unbounded nonnegative weight with $\sum \rho(m)/m < \infty$ -/

/-- A nonnegative weight supported on powers of $4$: $\rho(4^r) = 2^r$ for $r \ge 1$ and $0$
otherwise. -/
@[expose] noncomputable def unboundedSummableWeight (m : ℕ) : ℝ :=
  if m = 4 ^ Nat.log 4 m ∧ 4 ≤ m then (2 : ℝ) ^ Nat.log 4 m else 0

/-- Definitional equality for `unboundedSummableWeight`. -/
theorem unboundedSummableWeight_def (m : ℕ) :
    unboundedSummableWeight m =
      if m = 4 ^ Nat.log 4 m ∧ 4 ≤ m then (2 : ℝ) ^ Nat.log 4 m else 0 :=
  rfl

private lemma unboundedSummableWeight_four_pow_succ (r : ℕ) :
    unboundedSummableWeight (4 ^ (r + 1)) = (2 : ℝ) ^ (r + 1) := by
  have hlog : Nat.log 4 (4 ^ (r + 1)) = r + 1 := Nat.log_pow (by decide : 1 < 4) (r + 1)
  have hge4 : 4 ≤ 4 ^ (r + 1) := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.succ_le_succ (Nat.zero_le r))
    simpa [pow_one] using hpow
  rw [unboundedSummableWeight_def, hlog, ite_eq_left_iff.mpr]
  exact fun hnot ↦ absurd ⟨rfl, hge4⟩ hnot

private lemma unboundedSummableWeight_nonneg (m : ℕ) : 0 ≤ unboundedSummableWeight m := by
  rw [unboundedSummableWeight_def]; split_ifs <;> positivity

private lemma sum_range_unboundedSummableWeight_div_le (N : ℕ) :
    ∑ m ∈ Finset.range N, unboundedSummableWeight (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ 2 := by
  let S : Finset ℕ := (Finset.range N).filter fun m ↦
    m + 1 = 4 ^ Nat.log 4 (m + 1) ∧ 4 ≤ m + 1
  have hfilter :
      ∑ m ∈ Finset.range N, unboundedSummableWeight (m + 1) / ((m + 1 : ℕ) : ℝ) =
        ∑ m ∈ S, unboundedSummableWeight (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    refine (Finset.sum_filter_of_ne fun m _ hne ↦ ?_).symm
    by_contra hcond
    exact hne (by
      rw [unboundedSummableWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, zero_div])
  have hterm :
      ∑ m ∈ S, unboundedSummableWeight (m + 1) / ((m + 1 : ℕ) : ℝ) =
        ∑ m ∈ S, ((1 / 2 : ℝ) ^ Nat.log 4 (m + 1)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨heq, hge4⟩ := (Finset.mem_filter.mp hm).2
    have hval : unboundedSummableWeight (m + 1) = (2 : ℝ) ^ Nat.log 4 (m + 1) := by
      rw [unboundedSummableWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨heq, hge4⟩ h]
    have hcast : ((m + 1 : ℕ) : ℝ) = ((2 : ℝ) ^ Nat.log 4 (m + 1)) ^ 2 := by
      calc ((m + 1 : ℕ) : ℝ)
          = ((4 ^ Nat.log 4 (m + 1) : ℕ) : ℝ) := by exact_mod_cast heq
        _ = (4 : ℝ) ^ Nat.log 4 (m + 1) := by push_cast; rfl
        _ = ((2 : ℝ) ^ 2) ^ Nat.log 4 (m + 1) := by norm_num
        _ = ((2 : ℝ) ^ Nat.log 4 (m + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hval, hcast, sq, div_mul_eq_div_div, div_self (by positivity), one_div_pow]
  have hinj : Set.InjOn (fun m : ℕ ↦ Nat.log 4 (m + 1)) (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hlog
    dsimp only at hlog
    have h1 := (Finset.mem_filter.mp hm₁).2.1
    have h2 := (Finset.mem_filter.mp hm₂).2.1
    rw [hlog] at h1
    omega
  have himg_sub : S.image (fun m : ℕ ↦ Nat.log 4 (m + 1)) ⊆ Finset.range (N + 1) := by
    intro r hr
    obtain ⟨m, hmS, rfl⟩ := Finset.mem_image.mp hr
    have hmN : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
    have hle : Nat.log 4 (m + 1) ≤ m + 1 := Nat.log_le_self 4 (m + 1)
    exact Finset.mem_range.mpr (by omega)
  have hgeom : ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ r ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
    have heq : ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (N + 1) := by
      ring
    linarith
  calc ∑ m ∈ Finset.range N, unboundedSummableWeight (m + 1) / ((m + 1 : ℕ) : ℝ)
      = ∑ m ∈ S, ((1 / 2 : ℝ) ^ Nat.log 4 (m + 1)) := hfilter.trans hterm
    _ = ∑ r ∈ S.image (fun m : ℕ ↦ Nat.log 4 (m + 1)), (1 / 2 : ℝ) ^ r :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
    _ ≤ 2 := hgeom

/-- The weight `unboundedSummableWeight` is nonnegative and satisfies
$\sum_{m=1}^{\infty} \rho(m)/m < \infty$, yet it is unbounded, exceeds $1$ on an infinite set of
positive integers, and cannot be dominated pointwise by any weight satisfying $\rho' \le 1$. -/
theorem counterexample_wlog_weight_le_one :
    (∀ m : ℕ, 0 ≤ unboundedSummableWeight m) ∧
    Summable (fun m : ℕ ↦ unboundedSummableWeight (m + 1) / ((m + 1 : ℕ) : ℝ)) ∧
    (∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧ B < unboundedSummableWeight m) ∧
    {m : ℕ | 1 ≤ m ∧ 1 < unboundedSummableWeight m}.Infinite ∧
    (¬ ∃ ρ' : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → unboundedSummableWeight m ≤ ρ' m) ∧
      (∀ m : ℕ, 1 ≤ m → ρ' m ≤ 1)) := by
  refine ⟨unboundedSummableWeight_nonneg, ?_, ?_, ?_, ?_⟩
  · exact summable_of_sum_range_le
      (fun m ↦ div_nonneg (unboundedSummableWeight_nonneg (m + 1)) (Nat.cast_nonneg _))
      sum_range_unboundedSummableWeight_div_le
  · intro B
    obtain ⟨r, hr⟩ := exists_nat_gt B
    refine ⟨4 ^ (r + 1), Nat.one_le_pow _ _ (by decide), ?_⟩
    rw [unboundedSummableWeight_four_pow_succ]
    have hlt : r < 2 ^ (r + 1) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ r))
    exact hr.trans (by exact_mod_cast hlt : (r : ℝ) < (2 : ℝ) ^ (r + 1))
  · refine Set.infinite_of_forall_exists_gt fun n ↦
      ⟨4 ^ (n + 1), ⟨Nat.one_le_pow _ _ (by decide), ?_⟩, ?_⟩
    · rw [unboundedSummableWeight_four_pow_succ]
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        simpa [pow_one] using
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
      linarith
    · calc n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)
        _ ≤ 4 ^ (n + 1) := Nat.pow_le_pow_left (by decide : 2 ≤ 4) (n + 1)
  · rintro ⟨ρ', hle, hle1⟩
    have h4 : unboundedSummableWeight 4 = 2 := by
      simpa using unboundedSummableWeight_four_pow_succ 0
    linarith [hle 4 (by decide), hle1 4 (by decide)]

/-! ### Boundary-endpoint counterexample to the interval cover over $D(\omega)$ -/

private lemma single_mem_orderedNatTuples {m : ℕ} (hm : 1 ≤ m) :
    (fun _ : Fin 1 ↦ m) ∈ orderedNatTuples 1 m := by
  rw [mem_orderedNatTuples_iff]
  exact ⟨fun _ ↦ ⟨hm, le_rfl⟩, monotone_const, fun _ ↦ rfl⟩

private lemma powerTupleSum_single (β : ℝ) (m : ℕ) :
    powerTupleSum β (fun _ : Fin 1 ↦ m) = (m : ℝ) ^ β := by
  rw [powerTupleSum_def, Fin.sum_univ_one]

private lemma single_shift_inv_log_bound {m : ℕ} (hm : 4 ≤ m) {β : ℝ} (hβ : 1 ≤ β) :
    powerTupleSum (β - 1 / Real.log m) (fun _ : Fin 1 ↦ m) ≤
        powerTupleSum β (fun _ : Fin 1 ↦ m) - 1 ∧
      powerTupleSum β (fun _ : Fin 1 ↦ m) + 1 ≤
        powerTupleSum (β + 1 / Real.log m) (fun _ : Fin 1 ↦ m) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log m := Real.log_pos hm1
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ β := by
    calc (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      _ = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hm1.le hβ
  rw [powerTupleSum_single, powerTupleSum_single, powerTupleSum_single]
  constructor
  · have hstep : (m : ℝ) ^ (β - 1 / Real.log m) = (m : ℝ) ^ β * Real.exp (-1) := by
      rw [show β - 1 / Real.log m = β + -(1 / Real.log m) by ring, Real.rpow_add hm_pos,
        show (m : ℝ) ^ (-(1 / Real.log m)) = Real.exp (-1) by
          rw [Real.rpow_def_of_pos hm_pos, mul_neg, mul_one_div_cancel hlog_pos.ne']]
    rw [hstep]; nlinarith [Real.exp_neg_one_lt_half]
  · have hstep : (m : ℝ) ^ (β + 1 / Real.log m) = (m : ℝ) ^ β * Real.exp 1 := by
      rw [Real.rpow_add hm_pos, show (m : ℝ) ^ (1 / Real.log m) = Real.exp 1 by
          rw [Real.rpow_def_of_pos hm_pos, mul_one_div_cancel hlog_pos.ne']]
    rw [hstep]; nlinarith [Real.exp_one_gt_two]

private lemma summable_inv_sq_succ :
    Summable (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  exact ((summable_nat_add_iff 1).mpr hbase).congr fun n ↦ by
    rw [div_div, ← sq, one_div]

private lemma inv_mul_inv_eq_one_div_sq (m : ℕ) :
    (m : ℝ) ^ (-((1 : ℕ) : ℤ)) * (1 / (m : ℝ)) = 1 / (m : ℝ) ^ 2 := by
  rw [Nat.cast_one, zpow_neg, zpow_one, one_div, one_div, sq, ← mul_inv]

private lemma inv_sq_le_one_div_sixteen {m : ℕ} (hm : 4 ≤ m) :
    1 / (m : ℝ) ^ 2 ≤ 1 / 16 := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith : (16 : ℝ) ≤ (m : ℝ) ^ 2)

/-- There exist fixed real numbers $0 < \gamma < \Upsilon$ and a positive summable weight
$\rho(n) = 1/n \in (0, 1]$ such that for arbitrarily large $m$ there exists $\omega \in P_1(m)$
satisfying the $\pm 1/\log m$ shift inequalities on $[\gamma, \Upsilon]$, yet $U(\omega)$ is not
contained in $\bigcup_{h=1}^{g(\omega)}
[d(h, \omega) - u_-(h, \omega), d(h, \omega) + u_+(h, \omega)]$. -/
theorem counterexample_approxExponentSet_cover_arbitrarily_large_m :
    ∃ γ Υ : ℝ, 0 < γ ∧ γ < Υ ∧
      ∃ ρ : ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → 0 < ρ n ∧ ρ n ≤ 1) ∧
        Summable (fun n : ℕ ↦ ρ (n + 1) / ((n + 1 : ℕ) : ℝ)) ∧
        ∀ C : ℕ, ∃ (m : ℕ) (hm2 : 2 ≤ m), C ≤ m ∧
          ∃ (ω : Fin 1 → ℕ) (hω : ω ∈ orderedNatTuples 1 m),
            (∀ β ∈ Set.Icc γ Υ,
              powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1 ∧
              powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω) ∧
            ∃ θ ∈ approxExponentSet 1 m ρ γ Υ ω,
              ∀ h : ℕ, 1 ≤ h →
                h ≤ (intLevelSet_finite le_rfl hm2 (γ := γ) (Υ := Υ) hω).toFinset.card →
                θ ∉ Set.Icc
                  (sortedIntLevel γ Υ ω h -
                    offsetNeg m ω (sortedIntLevel γ Υ ω h) (ρ m))
                  (sortedIntLevel γ Υ ω h +
                    offsetPos m ω (sortedIntLevel γ Υ ω h) (ρ m)) := by
  let ρ : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
  have hρ_bounds : ∀ n : ℕ, 1 ≤ n → 0 < ρ n ∧ ρ n ≤ 1 := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨one_div_pos.mpr (by linarith), div_le_one_of_le₀ hn1 (by linarith)⟩
  let Φ : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2
  have hΦ : ∀ n : ℕ, 1 ≤ n → 0 < Φ n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [Φ]; positivity
  have hunc := uncountable_Ioo_inter_infinitely_many_pow_distInt_le hΦ
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  have hne : (Set.Ioo (2 : ℝ) 3 ∩ {θ : ℝ | 0 < θ ∧
      {m : ℕ | 1 ≤ m ∧ 0 < Real.distInt ((m : ℝ) ^ θ) ∧
        Real.distInt ((m : ℝ) ^ θ) ≤ Φ m}.Infinite}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hunc (hempty ▸ Set.countable_empty)
  obtain ⟨θ₀, hθ₀_Ioo, _, hS_inf⟩ := hne
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ 0 < Real.distInt ((m : ℝ) ^ θ₀) ∧
    Real.distInt ((m : ℝ) ^ θ₀) ≤ Φ m}
  let S_above : Set ℕ := {m : ℕ | m ∈ S ∧ (round ((m : ℝ) ^ θ₀) : ℝ) < (m : ℝ) ^ θ₀}
  let S_below : Set ℕ := {m : ℕ | m ∈ S ∧ (m : ℝ) ^ θ₀ < (round ((m : ℝ) ^ θ₀) : ℝ)}
  have hS_sub : S ⊆ S_above ∪ S_below := fun m hm ↦ by
    have hne_round : (m : ℝ) ^ θ₀ ≠ (round ((m : ℝ) ^ θ₀) : ℝ) := fun heq ↦ by
      have h0 : Real.distInt ((m : ℝ) ^ θ₀) = 0 := by rw [heq, Real.distInt_intCast]
      linarith [hm.2.1]
    exact (lt_or_gt_of_ne hne_round).elim
      (fun hlt ↦ Or.inr ⟨hm, hlt⟩) (fun hgt ↦ Or.inl ⟨hm, hgt⟩)
  rcases Set.infinite_union.mp (hS_inf.mono hS_sub) with h_above | h_below
  · refine ⟨θ₀, θ₀ + 1, by linarith [hθ₀_Ioo.1], by linarith, ρ, hρ_bounds,
      summable_inv_sq_succ, fun C ↦ ?_⟩
    obtain ⟨m, hm_above, hm_gt⟩ := h_above.exists_gt (max C 4)
    have hm4 : 4 ≤ m := (le_max_right C 4).trans hm_gt.le
    have hm2 : 2 ≤ m := by omega
    let ω : Fin 1 → ℕ := fun _ ↦ m
    have hω : ω ∈ orderedNatTuples 1 m := single_mem_orderedNatTuples (by omega)
    have hshift : ∀ β ∈ Set.Icc θ₀ (θ₀ + 1),
        powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1 ∧
        powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω := fun β hβ ↦
      single_shift_inv_log_bound hm4 (by linarith [hθ₀_Ioo.1, hβ.1])
    have htol : (m : ℝ) ^ (-((1 : ℕ) : ℤ)) * ρ m = 1 / (m : ℝ) ^ 2 := inv_mul_inv_eq_one_div_sq m
    have h16 := inv_sq_le_one_div_sixteen hm4
    refine ⟨m, hm2, (le_max_left C 4).trans hm_gt.le, ω, hω, hshift, θ₀,
      ⟨⟨le_rfl, by linarith⟩, by rw [powerTupleSum_single, htol]; exact hm_above.1.2.2⟩,
      fun h hh1 hh2 hmem_Icc ↦ ?_⟩
    let d : ℝ := sortedIntLevel θ₀ (θ₀ + 1) ω h
    obtain ⟨hd_Icc, hd_dist⟩ :=
      mem_intLevelSet_iff.mp (sortedIntLevel_mem le_rfl hm2 hω hh1 hh2)
    obtain ⟨z, hz⟩ := Real.distInt_eq_zero_iff.mp hd_dist
    let b : ℤ := round ((m : ℝ) ^ θ₀)
    have hdist : |(m : ℝ) ^ θ₀ - (b : ℝ)| ≤ 1 / (m : ℝ) ^ 2 := by
      simpa [Real.distInt_def, b, Φ] using hm_above.1.2.2
    have hpow_le_z : (m : ℝ) ^ θ₀ ≤ (z : ℝ) := by
      rw [← powerTupleSum_single, ← hz]
      exact (powerTupleSum_strictMono le_rfl hm2 hω).monotone hd_Icc.1
    have hbz : b < z := by exact_mod_cast hm_above.2.trans_le hpow_le_z
    have hb1_le_z : (b : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ z)
    have hoff := (offsetNeg_spec le_rfl hm2 hω (hshift d hd_Icc).1
      (hρ_bounds m (by omega)).1 (by rw [htol]; linarith)).2
    have hlt_val : powerTupleSum θ₀ ω < powerTupleSum (d - offsetNeg m ω d (ρ m)) ω := by
      rw [hoff, hz, htol, powerTupleSum_single]; linarith [(abs_le.mp hdist).2]
    exact not_le_of_gt
      ((powerTupleSum_strictMono le_rfl hm2 hω).lt_iff_lt.mp hlt_val) hmem_Icc.1
  · refine ⟨θ₀ / 2, θ₀, by linarith [hθ₀_Ioo.1], by linarith [hθ₀_Ioo.1], ρ, hρ_bounds,
      summable_inv_sq_succ, fun C ↦ ?_⟩
    obtain ⟨m, hm_below, hm_gt⟩ := h_below.exists_gt (max C 4)
    have hm4 : 4 ≤ m := (le_max_right C 4).trans hm_gt.le
    have hm2 : 2 ≤ m := by omega
    let ω : Fin 1 → ℕ := fun _ ↦ m
    have hω : ω ∈ orderedNatTuples 1 m := single_mem_orderedNatTuples (by omega)
    have hshift : ∀ β ∈ Set.Icc (θ₀ / 2) θ₀,
        powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1 ∧
        powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω := fun β hβ ↦
      single_shift_inv_log_bound hm4 (by linarith [hθ₀_Ioo.1, hβ.1])
    have htol : (m : ℝ) ^ (-((1 : ℕ) : ℤ)) * ρ m = 1 / (m : ℝ) ^ 2 := inv_mul_inv_eq_one_div_sq m
    have h16 := inv_sq_le_one_div_sixteen hm4
    refine ⟨m, hm2, (le_max_left C 4).trans hm_gt.le, ω, hω, hshift, θ₀,
      ⟨⟨by linarith [hθ₀_Ioo.1], le_rfl⟩,
        by rw [powerTupleSum_single, htol]; exact hm_below.1.2.2⟩,
      fun h hh1 hh2 hmem_Icc ↦ ?_⟩
    let d : ℝ := sortedIntLevel (θ₀ / 2) θ₀ ω h
    obtain ⟨hd_Icc, hd_dist⟩ :=
      mem_intLevelSet_iff.mp (sortedIntLevel_mem le_rfl hm2 hω hh1 hh2)
    obtain ⟨z, hz⟩ := Real.distInt_eq_zero_iff.mp hd_dist
    let b : ℤ := round ((m : ℝ) ^ θ₀)
    have hdist : |(m : ℝ) ^ θ₀ - (b : ℝ)| ≤ 1 / (m : ℝ) ^ 2 := by
      simpa [Real.distInt_def, b, Φ] using hm_below.1.2.2
    have hz_le_pow : (z : ℝ) ≤ (m : ℝ) ^ θ₀ := by
      rw [← powerTupleSum_single, ← hz]
      exact (powerTupleSum_strictMono le_rfl hm2 hω).monotone hd_Icc.2
    have hzb : z < b := by exact_mod_cast hz_le_pow.trans_lt hm_below.2
    have hz_le_b1 : (z : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : z + 1 ≤ b)
    have hoff := (offsetPos_spec le_rfl hm2 hω (hshift d hd_Icc).2
      (hρ_bounds m (by omega)).1 (by rw [htol]; linarith)).2
    have hlt_val : powerTupleSum (d + offsetPos m ω d (ρ m)) ω < powerTupleSum θ₀ ω := by
      rw [hoff, hz, htol, powerTupleSum_single]; linarith [(abs_le.mp hdist).1]
    exact not_le_of_gt
      ((powerTupleSum_strictMono le_rfl hm2 hω).lt_iff_lt.mp hlt_val) hmem_Icc.2

end Papers.arxiv_2503_15789
