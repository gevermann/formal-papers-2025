module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "On a family of sums of
   powers of the floor function and their links with generalized Dedekind sums",
   arXiv:2507.11666v1, https://arxiv.org/abs/2507.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import PaperLib.NumberTheory.GaussSum.DedekindSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums of Powers of the Floor Function: Definitions and Foundational Identities

This module formalizes the core definitions and foundational identities from Sections 1 and 2.1
(together with the remainder sums and Euclidean algorithm sequence from Sections 2.2 and 3.3) of
Steven Brown, *"On a family of sums of powers of the floor function and their links with
generalized Dedekind sums"* (`arXiv:2507.11666v1`), proved under standard Lean axioms.

For $r, n, m \in \mathbb{N}$, the floor-power sums are defined by
$\mathbf{S}_r(n, m) = \sum_{k=1}^{n-1} \lfloor k m / n \rfloor^r$. We establish their natural
division and zero-extended representations, low-degree Faulhaber sum formulas, remainder evaluation
for the midpoint-regularized sawtooth function `Real.periodicBernoulli 1`, real summation formulas
for the classical Dedekind sum `GaussSum.dedekindSum`, Zagier generalized Dedekind sums, modular
remainder sums $\mathbf{W}(n; a, b)$ and $\mathbf{W}(n; a)$, the Euclidean remainder sequence and
length, the coprime binomial symmetry relation, the gcd decomposition of $\mathbf{S}_r(n, m)$, and
closed forms for $\mathbf{S}_0(b, a)$ and $\mathbf{S}_1(n, m)$.

## Main declarations

- `Papers.arxiv_2507_11666.floorPowerSum`, `Papers.arxiv_2507_11666.faulhaberSum`:
  floor-power sums $\mathbf{S}_r(n, m)$, Faulhaber sums $\mathbf{F}_r(n)$, and closed forms for
  $0 \le r \le 3$.
- `Papers.arxiv_2507_11666.periodicBernoulli_one_div_of_not_dvd`,
  `Papers.arxiv_2507_11666.dedekindSum_cast_eq_sum_Icc`,
  `Papers.arxiv_2507_11666.dedekindSum_cast_eq_sum_Ico`,
  `Papers.arxiv_2507_11666.genDedekindSum`: Euclidean remainder evaluation of
  `Real.periodicBernoulli 1`, real summation characterizations of `GaussSum.dedekindSum`, and Zagier
  higher Dedekind sums $\delta(b; a_1, \dots, a_n)$.
- `Papers.arxiv_2507_11666.wSum2`, `Papers.arxiv_2507_11666.wSum`,
  `Papers.arxiv_2507_11666.euclidAuxF`, `Papers.arxiv_2507_11666.euclidSeq`,
  `Papers.arxiv_2507_11666.euclidLen`: modular remainder sums and Euclidean recursion functions.
- `Papers.arxiv_2507_11666.floor_add_floor_neg`,
  `Papers.arxiv_2507_11666.floorPowerSum_coprime_binomial_rel`,
  `Papers.arxiv_2507_11666.floorPowerSum_mul_decomp`,
  `Papers.arxiv_2507_11666.floorPowerSum_gcd_decomp`: floor reflection, coprime binomial
  relation, and gcd reduction for $\mathbf{S}_r$.
- `Papers.arxiv_2507_11666.floorPowerSum_zero_eq`,
  `Papers.arxiv_2507_11666.floorPowerSum_one_coprime_mul`,
  `Papers.arxiv_2507_11666.floorPowerSum_one_coprime`,
  `Papers.arxiv_2507_11666.floorPowerSum_one_eq_mul`,
  `Papers.arxiv_2507_11666.floorPowerSum_one_eq`: closed forms for $\mathbf{S}_0$ and
  $\mathbf{S}_1$.

## Source correspondence

- `submissionArxiv20250715.tex`:
  - Section 1.1 (`eq:def_Srnm`, `eq:def_Frn`, `eq:def_Dedekind_sum`, lines 90–125):
    `floorPowerSum`, `faulhaberSum`, `periodicBernoulli_one_div_of_not_dvd`,
    `dedekindSum_cast_eq_sum_Icc`, `dedekindSum_cast_eq_sum_Ico`, `genDedekindSum`.
  - Section 1.2, Footnote 1 (line 136) and Proposition 1 (`prop:rel_Srba_Siba`, lines 128–153):
    `floor_add_floor_neg`, `floorPowerSum_coprime_binomial_rel` (generalized to all
    $r \in \mathbb{N}$, dropping the spurious typographical coprimality phrasing on $r$).
  - Section 1.2, Proposition 2 (`prop:rel_Srnm_Siba`, lines 155–178):
    `floorPowerSum_mul_decomp`, `floorPowerSum_gcd_decomp`.
  - Section 2.1 (`eq:formula_S1nm`, `eq:formula_S0ba`, `eq:formula_S1ba`, lines 184–221):
    `floorPowerSum_zero_eq`, `floorPowerSum_one_coprime_mul`, `floorPowerSum_one_coprime`,
    `floorPowerSum_one_eq_mul`, `floorPowerSum_one_eq`.
  - Section 2.2 (`eq:Wnab`, `eq:Wna`, lines 250–260) and Section 3.3 (`eq:def_f`, lines 446–455):
    `wSum2`, `wSum`, `euclidAuxF`, `euclidSeq`, `euclidLen`.
-/

public section

namespace Papers.arxiv_2507_11666

/-- Decidability of $x \in \mathbb{Z}$ in $\mathbb{R}$ via comparison with $\lfloor x \rfloor$. -/
noncomputable scoped instance instDecidableMemRangeIntCast (x : ℝ) :
    Decidable (x ∈ Set.range (Int.cast : ℤ → ℝ)) :=
  decidable_of_iff ((⌊x⌋ : ℝ) = x)
    ⟨fun h ↦ ⟨⌊x⌋, h⟩, fun ⟨z, hz⟩ ↦ by subst hz; rw [Int.floor_intCast]⟩

/-! ### Floor-power sums -/

/-- The sum $\mathbf{S}_r(n, m) = \sum_{k=1}^{n-1} \lfloor k m / n \rfloor^r$ of $r$-th powers of
integer parts of multiples of $m / n$. -/
noncomputable def floorPowerSum (r n m : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ico 1 n, ⌊((k : ℝ) * (m : ℝ)) / (n : ℝ)⌋ ^ r

/-- Definitional unfolding of `floorPowerSum`. -/
theorem floorPowerSum_def (r n m : ℕ) :
    floorPowerSum r n m = ∑ k ∈ Finset.Ico 1 n, ⌊((k : ℝ) * (m : ℝ)) / (n : ℝ)⌋ ^ r := by rfl

/-- At $n = 0$, the summation index set $[1, 0)$ is empty, so $\mathbf{S}_r(0, m) = 0$. -/
@[simp] theorem floorPowerSum_zero_n (r m : ℕ) : floorPowerSum r 0 m = 0 := by simp [floorPowerSum]

/-- At $n = 1$, the summation index set $[1, 1)$ is empty, so $\mathbf{S}_r(1, m) = 0$. -/
@[simp] theorem floorPowerSum_one_n (r m : ℕ) : floorPowerSum r 1 m = 0 := by simp [floorPowerSum]

private lemma floor_natMul_div (k m n : ℕ) :
    ⌊((k : ℝ) * (m : ℝ)) / (n : ℝ)⌋ = (((k * m) / n : ℕ) : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Int.floor_eq_iff, le_div_iff₀ hn_pos, div_lt_iff₀ hn_pos]
    refine ⟨by exact_mod_cast Nat.div_mul_le_self (k * m) n, ?_⟩
    have hlt : k * m < ((k * m) / n + 1) * n := by
      have hdiv := Nat.div_add_mod (k * m) n
      have hmod := Nat.mod_lt (k * m) (Nat.pos_of_ne_zero hn)
      nlinarith
    exact_mod_cast hlt

/-- For natural numbers $r, n, m$, the real floor $\lfloor k m / n \rfloor$ agrees with Euclidean
natural-number division $(k m) / n$ on every summand of `floorPowerSum`. -/
theorem floorPowerSum_eq_sum_natDiv (r n m : ℕ) :
    floorPowerSum r n m = ∑ k ∈ Finset.Ico 1 n, (((k * m) / n : ℕ) : ℤ) ^ r := by
  rw [floorPowerSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [floor_natMul_div]

/-- When $0 < r$, extending the summation range of `floorPowerSum` down to $k = 0$ leaves the sum
unchanged because the $k = 0$ term vanishes. -/
theorem floorPowerSum_eq_sum_range {r : ℕ} (hr : 0 < r) (n m : ℕ) :
    floorPowerSum r n m = ∑ k ∈ Finset.range n, ⌊((k : ℝ) * (m : ℝ)) / (n : ℝ)⌋ ^ r := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [floorPowerSum_def, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hn_pos (fun k ↦ ⌊((k : ℝ) * (m : ℝ)) / (n : ℝ)⌋ ^ r)]
    simp [zero_pow hr.ne']

/-! ### Faulhaber power sums -/

/-- The Faulhaber sum $\mathbf{F}_r(n) = \sum_{i=0}^n i^r$ over the closed interval $[0, n]$. -/
def faulhaberSum (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 0 n, (i : ℤ) ^ r

/-- Definitional unfolding of `faulhaberSum`. -/
theorem faulhaberSum_def (r n : ℕ) :
    faulhaberSum r n = ∑ i ∈ Finset.Icc 0 n, (i : ℤ) ^ r := by rfl

/-- Representation of `faulhaberSum r n` as a sum over `Finset.range (n + 1)`. -/
theorem faulhaberSum_eq_sum_range (r n : ℕ) :
    faulhaberSum r n = ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ r := by
  rw [faulhaberSum_def, ← Nat.range_succ_eq_Icc_zero]

private lemma faulhaberSum_one_mul_eq (n : ℕ) :
    2 * faulhaberSum 1 n = (n : ℤ) * ((n : ℤ) + 1) := by
  rw [faulhaberSum_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma faulhaberSum_two_mul_eq (n : ℕ) :
    6 * faulhaberSum 2 n = (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) := by
  rw [faulhaberSum_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma faulhaberSum_three_mul_eq (n : ℕ) :
    4 * faulhaberSum 3 n = (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ 2 := by
  rw [faulhaberSum_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- For $0 < d$, the degree-zero Faulhaber sum up to $d - 1$ equals $d$. -/
theorem faulhaberSum_zero_pred {d : ℕ} (hd : 0 < d) : faulhaberSum 0 (d - 1) = d := by
  rcases d with _ | d; · omega
  simp [faulhaberSum_eq_sum_range]

/-- Cleared-denominator closed form $2\,\mathbf{F}_1(d - 1) = (d - 1) d$ for $0 < d$. -/
theorem faulhaberSum_one_pred_mul {d : ℕ} (hd : 0 < d) :
    2 * faulhaberSum 1 (d - 1) = ((d : ℤ) - 1) * d := by
  rcases d with _ | d; · omega
  simpa using faulhaberSum_one_mul_eq d

/-- Real closed form $\mathbf{F}_1(d - 1) = (d - 1) d / 2$ for $0 < d$. -/
theorem faulhaberSum_one_pred {d : ℕ} (hd : 0 < d) :
    (faulhaberSum 1 (d - 1) : ℝ) = ((d : ℝ) - 1) * d / 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (faulhaberSum_one_pred_mul hd)
  push_cast at h; linarith

/-- Cleared-denominator closed form $6\,\mathbf{F}_2(d - 1) = (d - 1) d (2 d - 1)$ for $0 < d$. -/
theorem faulhaberSum_two_pred_mul {d : ℕ} (hd : 0 < d) :
    6 * faulhaberSum 2 (d - 1) = ((d : ℤ) - 1) * d * (2 * (d : ℤ) - 1) := by
  rcases d with _ | d; · omega
  have h := faulhaberSum_two_mul_eq d
  change 6 * faulhaberSum 2 d = (((d + 1 : ℕ) : ℤ) - 1) * ((d + 1 : ℕ) : ℤ) *
    (2 * ((d + 1 : ℕ) : ℤ) - 1)
  push_cast; linarith

/-- Real closed form $\mathbf{F}_2(d - 1) = (d - 1) d (2 d - 1) / 6$ for $0 < d$. -/
theorem faulhaberSum_two_pred {d : ℕ} (hd : 0 < d) :
    (faulhaberSum 2 (d - 1) : ℝ) = ((d : ℝ) - 1) * d * (2 * (d : ℝ) - 1) / 6 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (faulhaberSum_two_pred_mul hd)
  push_cast at h; linarith

/-- Real closed form $\mathbf{F}_2(n) = n (n + 1) (2 n + 1) / 6$ for any $n \in \mathbb{N}$. -/
theorem faulhaberSum_two_eq (n : ℕ) :
    (faulhaberSum 2 n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (faulhaberSum_two_mul_eq n)
  push_cast at h; linarith

/-- Cleared-denominator closed form $4\,\mathbf{F}_3(d - 1) = (d - 1)^2 d^2$ for $0 < d$. -/
theorem faulhaberSum_three_pred_mul {d : ℕ} (hd : 0 < d) :
    4 * faulhaberSum 3 (d - 1) = ((d : ℤ) - 1) ^ 2 * (d : ℤ) ^ 2 := by
  rcases d with _ | d; · omega
  simpa using faulhaberSum_three_mul_eq d

/-- Real closed form $\mathbf{F}_3(d - 1) = (d - 1)^2 d^2 / 4$ for $0 < d$. -/
theorem faulhaberSum_three_pred {d : ℕ} (hd : 0 < d) :
    (faulhaberSum 3 (d - 1) : ℝ) = ((d : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 / 4 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (faulhaberSum_three_pred_mul hd)
  push_cast at h; linarith

/-! ### Floor of negated reals and the midpoint-regularized sawtooth function -/

/-- For every $x \in \mathbb{R}$, the sum $\lfloor x \rfloor + \lfloor -x \rfloor$ equals $0$ when
$x$ is an integer and $-1$ otherwise. -/
theorem floor_add_floor_neg (x : ℝ) :
    ⌊x⌋ + ⌊-x⌋ = if x ∈ Set.range Int.cast then 0 else -1 := by
  split_ifs with hx
  · rcases hx with ⟨z, rfl⟩
    rw [← Int.cast_neg, Int.floor_intCast, Int.floor_intCast, add_neg_cancel]
  · have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx ⟨⌊x⌋, h⟩
    have hhi : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hneg : ⌊-x⌋ = -1 - ⌊x⌋ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega

/-- For $0 < n$ and an integer $m$ not divisible by $n$, `Real.periodicBernoulli 1 (m / n)`
evaluates to $(m \bmod n) / n - 1 / 2$ using the nonnegative Euclidean remainder $m \bmod n$. -/
theorem periodicBernoulli_one_div_of_not_dvd {m : ℤ} {n : ℕ} (hn : 0 < n) (hndvd : ¬ (n : ℤ) ∣ m) :
    Real.periodicBernoulli 1 ((m : ℝ) / (n : ℝ)) = ((m % (n : ℤ) : ℤ) : ℝ) / (n : ℝ) - 1 / 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnZ : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  have hmod_ne : m % (n : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
  have hmod_pos : 0 < m % (n : ℤ) := lt_of_le_of_ne (Int.emod_nonneg m hnZ.ne') hmod_ne.symm
  have hdecompR :
      (m : ℝ) / (n : ℝ) = ((m % (n : ℤ) : ℤ) : ℝ) / (n : ℝ) + ((m / (n : ℤ) : ℤ) : ℝ) := by
    have hcast : (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) + ((m % (n : ℤ) : ℤ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.mul_ediv_add_emod m (n : ℤ)
    rw [← hcast]; field_simp [hnR.ne']; ring
  have hrem_pos : (0 : ℝ) < ((m % (n : ℤ) : ℤ) : ℝ) / (n : ℝ) :=
    div_pos (Int.cast_pos.mpr hmod_pos) hnR
  have hrem_lt : ((m % (n : ℤ) : ℤ) : ℝ) / (n : ℝ) < 1 := by
    rw [div_lt_one hnR]; exact_mod_cast Int.emod_lt_of_pos m hnZ
  have hfr : Int.fract ((m : ℝ) / (n : ℝ)) = ((m % (n : ℤ) : ℤ) : ℝ) / (n : ℝ) := by
    rw [hdecompR, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hrem_pos.le, hrem_lt⟩]
  have hfr_ne : Int.fract ((m : ℝ) / (n : ℝ)) ≠ 0 := by rw [hfr]; exact hrem_pos.ne'
  rw [Real.periodicBernoulli_one]
  split_ifs with h0
  · exact absurd h0 hfr_ne
  · rw [hfr]

/-! ### Classical and generalized Dedekind sums -/

/-- Real summation representation of `GaussSum.dedekindSum (b : ℤ) (a : ℤ)` over the closed
interval $[1, a]$ in terms of `Real.periodicBernoulli 1`. -/
theorem dedekindSum_cast_eq_sum_Icc (b a : ℕ) :
    (GaussSum.dedekindSum (b : ℤ) (a : ℤ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 a,
        Real.periodicBernoulli 1 (((k : ℝ) * (b : ℝ)) / (a : ℝ)) *
          Real.periodicBernoulli 1 ((k : ℝ) / (a : ℝ)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have ha : 0 < a := Nat.pos_of_ne_zero ha0
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
    rw [← Finset.insert_right_Ico ha, Finset.sum_insert Finset.right_notMem_Ico]
    have htop : Real.periodicBernoulli 1 ((a : ℝ) / (a : ℝ)) = 0 := by
      rw [div_self haR]
      exact Real.periodicBernoulli_one_of_fract_eq_zero Int.fract_one
    rw [htop, mul_zero, zero_add, GaussSum.dedekindSum_def, Int.natAbs_natCast, Int.cast_natCast,
      Rat.cast_sum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot ha]
    have hbot :
        ((Rat.periodicBernoulli 1 ((0 : ℕ) / (a : ℚ)) *
          Rat.periodicBernoulli 1 ((b : ℚ) * (0 : ℕ) / (a : ℚ)) : ℚ) : ℝ) = 0 := by
      simp [Rat.periodicBernoulli_one_of_fract_eq_zero]
    rw [hbot, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Rat.cast_mul, Real.periodicBernoulli_ratCast, Real.periodicBernoulli_ratCast]
    push_cast
    rw [show (b : ℝ) * (k : ℝ) / (a : ℝ) = ((k : ℝ) * (b : ℝ)) / (a : ℝ) by ring, mul_comm]

/-- For $0 < a$, the $k = a$ summand vanishes, so `GaussSum.dedekindSum (b : ℤ) (a : ℤ)` cast to
$\mathbb{R}$ equals the sum over $[1, a)$ in terms of `Real.periodicBernoulli 1`. -/
theorem dedekindSum_cast_eq_sum_Ico {b a : ℕ} (ha : 0 < a) :
    (GaussSum.dedekindSum (b : ℤ) (a : ℤ) : ℝ) =
      ∑ k ∈ Finset.Ico 1 a,
        Real.periodicBernoulli 1 (((k : ℝ) * (b : ℝ)) / (a : ℝ)) *
          Real.periodicBernoulli 1 ((k : ℝ) / (a : ℝ)) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [dedekindSum_cast_eq_sum_Icc, ← Finset.insert_right_Ico ha,
    Finset.sum_insert Finset.right_notMem_Ico]
  have htop : Real.periodicBernoulli 1 ((a : ℝ) / (a : ℝ)) = 0 := by
    rw [div_self haR]
    exact Real.periodicBernoulli_one_of_fract_eq_zero Int.fract_one
  simp [htop]

/-- Zagier's generalized Dedekind sum
$\delta(b; a_1, \dots, a_n) = 2^n b^{n-1} \sum_{k=1}^{b-1} \prod_{i=1}^n ((k a_i / b))$. -/
noncomputable def genDedekindSum (b : ℕ) (as : List ℕ) : ℝ :=
  (2 : ℝ) ^ as.length * (b : ℝ) ^ ((as.length : ℤ) - 1) *
    ∑ k ∈ Finset.Ico 1 b,
      (as.map fun a : ℕ ↦ Real.periodicBernoulli 1 (((k : ℝ) * (a : ℝ)) / (b : ℝ))).prod

/-- Definitional unfolding of `genDedekindSum`. -/
theorem genDedekindSum_def (b : ℕ) (as : List ℕ) :
    genDedekindSum b as =
      (2 : ℝ) ^ as.length * (b : ℝ) ^ ((as.length : ℤ) - 1) *
        ∑ k ∈ Finset.Ico 1 b,
          (as.map fun a : ℕ ↦
            Real.periodicBernoulli 1 (((k : ℝ) * (a : ℝ)) / (b : ℝ))).prod := by rfl

/-- Evaluation of `genDedekindSum` on a tuple `List.ofFn a` in terms of a product over `Fin n`. -/
@[simp] theorem genDedekindSum_ofFn {n : ℕ} (b : ℕ) (a : Fin n → ℕ) :
    genDedekindSum b (List.ofFn a) =
      (2 : ℝ) ^ n * (b : ℝ) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.Ico 1 b,
          ∏ i : Fin n, Real.periodicBernoulli 1 (((k : ℝ) * (a i : ℝ)) / (b : ℝ)) := by
  rw [genDedekindSum_def, List.length_ofFn]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [List.map_ofFn]
  simpa [Function.comp_def] using List.prod_ofFn

/-! ### Remainder correlation sums $\mathbf{W}(n; a, b)$ and $\mathbf{W}(n; a)$ -/

/-- The two-parameter modular remainder sum
$\mathbf{W}(n; a, b) = \sum_{k=1}^{n-1} (a k \bmod n)(b k \bmod n)$. -/
def wSum2 (n : ℕ) (a b : ℤ) : ℤ :=
  ∑ k ∈ Finset.Ico 1 n, ((a * (k : ℤ)) % (n : ℤ)) * ((b * (k : ℤ)) % (n : ℤ))

/-- Definitional unfolding of `wSum2`. -/
theorem wSum2_def (n : ℕ) (a b : ℤ) :
    wSum2 n a b =
      ∑ k ∈ Finset.Ico 1 n, ((a * (k : ℤ)) % (n : ℤ)) * ((b * (k : ℤ)) % (n : ℤ)) := by rfl

/-- Symmetry $\mathbf{W}(n; a, b) = \mathbf{W}(n; b, a)$ in the multiplier arguments. -/
theorem wSum2_comm (n : ℕ) (a b : ℤ) : wSum2 n a b = wSum2 n b a := by
  rw [wSum2_def, wSum2_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- At $n = 0$, the summation range $[1, 0)$ is empty, so $\mathbf{W}(0; a, b) = 0$. -/
@[simp] theorem wSum2_zero_left (a b : ℤ) : wSum2 0 a b = 0 := by simp [wSum2]

/-- At $n = 1$, the summation range $[1, 1)$ is empty, so $\mathbf{W}(1; a, b) = 0$. -/
@[simp] theorem wSum2_one_left (a b : ℤ) : wSum2 1 a b = 0 := by simp [wSum2]

/-- The single-parameter modular remainder sum $\mathbf{W}(n; a) = \mathbf{W}(n; a, 1)$. -/
def wSum (n : ℕ) (a : ℤ) : ℤ :=
  wSum2 n a 1

/-- Definitional unfolding of `wSum`. -/
theorem wSum_def (n : ℕ) (a : ℤ) : wSum n a = wSum2 n a 1 := by rfl

/-- Explicit summation formula $\mathbf{W}(n; a) = \sum_{k=1}^{n-1} k (a k \bmod n)$. -/
theorem wSum_eq_sum (n : ℕ) (a : ℤ) :
    wSum n a = ∑ k ∈ Finset.Ico 1 n, (k : ℤ) * ((a * (k : ℤ)) % (n : ℤ)) := by
  rw [wSum_def, wSum2_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hmod : (1 * (k : ℤ)) % (n : ℤ) = (k : ℤ) := by
    rw [one_mul]; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod, mul_comm]

/-- At $n = 0$, $\mathbf{W}(0; a) = 0$. -/
@[simp] theorem wSum_zero_left (a : ℤ) : wSum 0 a = 0 := by simp [wSum]

/-- At $n = 1$, $\mathbf{W}(1; a) = 0$. -/
@[simp] theorem wSum_one_left (a : ℤ) : wSum 1 a = 0 := by simp [wSum]

/-- At $a = 0$, every modular remainder vanishes, so $\mathbf{W}(n; 0) = 0$. -/
@[simp] theorem wSum_zero_right (n : ℕ) : wSum n 0 = 0 := by simp [wSum, wSum2]

/-! ### Euclidean algorithm auxiliary function, remainder sequence, and length -/

/-- Auxiliary rational function
$f(x, y) = \frac{x}{12 y}\bigl((1 + x^2)(1 + y^2) - x y (x - 3)(y - 3)\bigr)$ governing one step
of the Euclidean reciprocity recursion for $\mathbf{W}(a; b)$. -/
noncomputable def euclidAuxF (x y : ℝ) : ℝ :=
  (x / (12 * y)) * ((1 + x ^ 2) * (1 + y ^ 2) - x * y * (x - 3) * (y - 3))

/-- Definitional unfolding of `euclidAuxF`. -/
theorem euclidAuxF_def (x y : ℝ) :
    euclidAuxF x y =
      (x / (12 * y)) * ((1 + x ^ 2) * (1 + y ^ 2) - x * y * (x - 3) * (y - 3)) := by rfl

/-- Sequence $(u_i)_{i \ge 0}$ of Euclidean remainders initialized by $u_0 = a$, $u_1 = b$, and
$u_{i+2} = u_i \bmod u_{i+1}$ (with $u_{i+2} = 0$ once $u_{i+1} = 0$). -/
def euclidSeq (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | i + 2 => if euclidSeq a b (i + 1) = 0 then 0 else euclidSeq a b i % euclidSeq a b (i + 1)

/-- Initial value $u_0 = a$ of `euclidSeq`. -/
@[simp] theorem euclidSeq_zero (a b : ℕ) : euclidSeq a b 0 = a := by rfl

/-- Second value $u_1 = b$ of `euclidSeq`. -/
@[simp] theorem euclidSeq_one (a b : ℕ) : euclidSeq a b 1 = b := by rfl

/-- Two-step recurrence equation for `euclidSeq`. -/
theorem euclidSeq_add_two (a b i : ℕ) :
    euclidSeq a b (i + 2) =
      if euclidSeq a b (i + 1) = 0 then 0 else euclidSeq a b i % euclidSeq a b (i + 1) := by rfl

/-- When $u_{i+1} > 0$, the next Euclidean remainder satisfies $u_{i+2} = u_i \bmod u_{i+1}$. -/
theorem euclidSeq_add_two_of_pos {a b i : ℕ} (h : 0 < euclidSeq a b (i + 1)) :
    euclidSeq a b (i + 2) = euclidSeq a b i % euclidSeq a b (i + 1) := by
  rw [euclidSeq_add_two]; simp [h.ne']

/-- For $0 < b$, shifting `euclidSeq a b` by one index agrees with `euclidSeq b (a % b)`. -/
theorem euclidSeq_succ_eq {a b : ℕ} (hb : 0 < b) (k : ℕ) :
    euclidSeq a b (k + 1) = euclidSeq b (a % b) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => simp [euclidSeq_add_two, hb.ne']
    | m + 2 =>
      rw [euclidSeq_add_two a b (m + 1), euclidSeq_add_two b (a % b) m,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Stopping index $N$ of the Euclidean remainder sequence for $(a, b)$, equal to $0$ when $b = 0$,
$1$ when $b = 1$, and $1 + \mathrm{euclidLen}(b, a \bmod b)$ when $b > 1$. -/
def euclidLen (a b : ℕ) : ℕ :=
  if b = 0 then 0 else if b = 1 then 1 else 1 + euclidLen b (a % b)
termination_by b
decreasing_by
  exact Nat.mod_lt a (by omega)

/-- Unfolding equation for `euclidLen`. -/
theorem euclidLen_def (a b : ℕ) :
    euclidLen a b = if b = 0 then 0 else if b = 1 then 1 else 1 + euclidLen b (a % b) := by
  rw [euclidLen]

/-- At $b = 0$, `euclidLen a 0 = 0`. -/
@[simp] theorem euclidLen_zero (a : ℕ) : euclidLen a 0 = 0 := by rw [euclidLen_def]; simp

/-- At $b = 1$, `euclidLen a 1 = 1`. -/
@[simp] theorem euclidLen_one (a : ℕ) : euclidLen a 1 = 1 := by rw [euclidLen_def]; simp

/-- Step recursion `euclidLen a b = 1 + euclidLen b (a % b)` whenever $1 < b$. -/
theorem euclidLen_of_gt_one (a : ℕ) {b : ℕ} (hb : 1 < b) :
    euclidLen a b = 1 + euclidLen b (a % b) := by
  rw [euclidLen_def]
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  simp [hb0, hb1]

/-! ### General binomial symmetry and gcd decomposition for $\mathbf{S}_r$ -/

/-- For positive coprime integers $a$ and $b$ and any exponent $r \in \mathbb{N}$, the floor-power
sums satisfy the binomial relation
$\mathbf{S}_r(b, a) + \sum_{i=0}^r (-1)^{i+1} \binom{r}{i} (a - 1)^{r-i} \mathbf{S}_i(b, a) = 0$. -/
theorem floorPowerSum_coprime_binomial_rel {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (r : ℕ) :
    floorPowerSum r b a +
      ∑ i ∈ Finset.Icc 0 r,
        (-1 : ℤ) ^ (i + 1) * (r.choose i : ℤ) * ((a : ℤ) - 1) ^ (r - i) *
          floorPowerSum i b a = 0 := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let u : ℕ → ℤ := fun k ↦ ⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋
  have hterm : ∀ k ∈ Finset.Ico 1 b,
      u k ^ r - u (b - k) ^ r =
        u k ^ r + ∑ i ∈ Finset.Icc 0 r,
          (-1 : ℤ) ^ (i + 1) * (r.choose i : ℤ) * ((a : ℤ) - 1) ^ (r - i) * u k ^ i := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    have hnotInt : ((k : ℝ) * (a : ℝ)) / (b : ℝ) ∉ Set.range Int.cast := by
      rintro ⟨z, hz⟩
      have hposR : (0 : ℝ) < ((k : ℝ) * (a : ℝ)) / (b : ℝ) :=
        div_pos (mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr ha)) (Nat.cast_pos.mpr hb)
      have hz_pos : 0 < z := Int.cast_pos.mp (hz.symm ▸ hposR)
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz_pos.le
      have h := congrArg (· * (b : ℝ)) hz
      rw [div_mul_cancel₀ _ hbR] at h
      have hmulN : m * b = k * a := by exact_mod_cast h
      have hbk : b ∣ k := hab.symm.dvd_of_dvd_mul_right ⟨m, by linarith⟩
      exact absurd (Nat.le_of_dvd hk1 hbk) (by omega)
    have hfl : ⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋ + ⌊-(((k : ℝ) * (a : ℝ)) / (b : ℝ))⌋ = -1 := by
      simpa [hnotInt] using floor_add_floor_neg (((k : ℝ) * (a : ℝ)) / (b : ℝ))
    have hreflect_arg :
        (((b - k : ℕ) : ℝ) * (a : ℝ)) / (b : ℝ) =
          -(((k : ℝ) * (a : ℝ)) / (b : ℝ)) + ((a : ℤ) : ℝ) := by
      rw [Nat.cast_sub hk2.le]; push_cast; field_simp [hbR]; ring
    have hub : u (b - k) = (-u k) + ((a : ℤ) - 1) := by
      dsimp only [u]; rw [hreflect_arg, Int.floor_add_intCast]; linarith
    have hbinom : ((-u k) + ((a : ℤ) - 1)) ^ r =
        ∑ i ∈ Finset.Icc 0 r, (r.choose i : ℤ) * ((a : ℤ) - 1) ^ (r - i) * (-u k) ^ i := by
      rw [← Nat.range_succ_eq_Icc_zero, add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hub, hbinom, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (-u k) ^ i = (-1 : ℤ) ^ i * u k ^ i by rw [neg_eq_neg_one_mul, mul_pow], pow_succ]
    ring
  have hrefl_sum : ∑ k ∈ Finset.Ico 1 b, u (b - k) ^ r = ∑ k ∈ Finset.Ico 1 b, u k ^ r := by
    refine Finset.sum_bij (fun k _ ↦ b - k)
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Ico] at hk ⊢; omega
    · rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · rw [Finset.mem_Ico] at hk
      exact ⟨b - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsum_zero : ∑ k ∈ Finset.Ico 1 b, (u k ^ r - u (b - k) ^ r) = 0 := by
    rw [Finset.sum_sub_distrib, hrefl_sum, sub_self]
  have hsum_rhs :
      ∑ k ∈ Finset.Ico 1 b, (u k ^ r - u (b - k) ^ r) =
        floorPowerSum r b a +
          ∑ i ∈ Finset.Icc 0 r,
            (-1 : ℤ) ^ (i + 1) * (r.choose i : ℤ) * ((a : ℤ) - 1) ^ (r - i) *
              floorPowerSum i b a := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, floorPowerSum_def]
  linarith

private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (d b : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.range (d * b), f m =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range b, f (i * b + j) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Factored decomposition of $\mathbf{S}_r(d b, d a)$ for $d, b, r > 0$ and any $a \in \mathbb{N}$
in terms of Faulhaber sums up to $d - 1$ and the floor-power sums $\mathbf{S}_{r-k}(b, a)$. -/
theorem floorPowerSum_mul_decomp {d b a r : ℕ} (hd : 0 < d) (hb : 0 < b) (hr : 0 < r) :
    floorPowerSum r (d * b) (d * a) =
      (a : ℤ) ^ r * faulhaberSum r (d - 1) +
        ∑ k ∈ Finset.Icc 0 r,
          (r.choose k : ℤ) * (a : ℤ) ^ k * faulhaberSum k (d - 1) *
            floorPowerSum (r - k) b a := by
  rw [floorPowerSum_eq_sum_range hr (d * b) (d * a)]
  have hcancel : ∀ m : ℕ,
      ⌊((m : ℝ) * ((d * a : ℕ) : ℝ)) / ((d * b : ℕ) : ℝ)⌋ = (((m * a) / b : ℕ) : ℤ) := by
    intro m
    rw [floor_natMul_div]
    congr 1
    rw [show m * (d * a) = d * (m * a) by ring, Nat.mul_div_mul_left (m * a) b hd]
  simp_rw [hcancel]
  rw [sum_range_mul_eq d b (fun m ↦ (((m * a) / b : ℕ) : ℤ) ^ r)]
  let u : ℕ → ℤ := fun j ↦ (((j * a) / b : ℕ) : ℤ)
  have hstep : ∀ i j : ℕ,
      ((((i * b + j) * a) / b : ℕ) : ℤ) ^ r =
        ∑ k ∈ Finset.Icc 0 r, (r.choose k : ℤ) * (a : ℤ) ^ k * (i : ℤ) ^ k * u j ^ (r - k) := by
    intro i j
    have hdiv : ((i * b + j) * a) / b = (j * a) / b + i * a := by
      rw [show (i * b + j) * a = j * a + b * (i * a) by ring,
        Nat.add_mul_div_left (j * a) (i * a) hb]
    rw [hdiv, Nat.cast_add, Nat.cast_mul]
    change (u j + (i : ℤ) * (a : ℤ)) ^ r = _
    rw [show u j + (i : ℤ) * (a : ℤ) = ((i : ℤ) * (a : ℤ)) + u j by ring, add_pow,
      ← Nat.range_succ_eq_Icc_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hstep]
  have hswap :
      (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range b,
        ∑ k ∈ Finset.Icc 0 r, (r.choose k : ℤ) * (a : ℤ) ^ k * (i : ℤ) ^ k * u j ^ (r - k)) =
      ∑ k ∈ Finset.Icc 0 r,
        (r.choose k : ℤ) * (a : ℤ) ^ k * (∑ i ∈ Finset.range d, (i : ℤ) ^ k) *
          (∑ j ∈ Finset.range b, u j ^ (r - k)) := by
    calc
      (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range b,
          ∑ k ∈ Finset.Icc 0 r, (r.choose k : ℤ) * (a : ℤ) ^ k * (i : ℤ) ^ k * u j ^ (r - k))
        = ∑ i ∈ Finset.range d, ∑ k ∈ Finset.Icc 0 r,
            ∑ j ∈ Finset.range b,
              (r.choose k : ℤ) * (a : ℤ) ^ k * (i : ℤ) ^ k * u j ^ (r - k) := by
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 0 r, ∑ i ∈ Finset.range d,
            ∑ j ∈ Finset.range b,
              (r.choose k : ℤ) * (a : ℤ) ^ k * (i : ℤ) ^ k * u j ^ (r - k) := by
          exact Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 0 r,
            (r.choose k : ℤ) * (a : ℤ) ^ k * (∑ i ∈ Finset.range d, (i : ℤ) ^ k) *
              (∑ j ∈ Finset.range b, u j ^ (r - k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hi : ∀ i : ℕ,
              (∑ j ∈ Finset.range b,
                (r.choose k : ℤ) * (a : ℤ) ^ k * (i : ℤ) ^ k * u j ^ (r - k)) =
              ((r.choose k : ℤ) * (a : ℤ) ^ k * (i : ℤ) ^ k) *
                ∑ j ∈ Finset.range b, u j ^ (r - k) :=
            fun _ ↦ (Finset.mul_sum _ _ _).symm
          simp_rw [hi, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  have hfaul : ∀ k : ℕ, ∑ i ∈ Finset.range d, (i : ℤ) ^ k = faulhaberSum k (d - 1) := fun k ↦ by
    rw [faulhaberSum_eq_sum_range, Nat.sub_add_cancel hd]
  have hinner : ∀ k ∈ Finset.Icc 0 r,
      ∑ j ∈ Finset.range b, u j ^ (r - k) =
        (if k = r then 1 else 0) + floorPowerSum (r - k) b a := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hb, floorPowerSum_eq_sum_natDiv]
    rw [show u 0 = 0 by simp [u]]
    congr 1
    by_cases hkr : k = r
    · subst hkr; simp
    · have hpos : 0 < r - k := by omega
      simp [hkr, zero_pow hpos.ne']
  have hrewrite :
      (∑ k ∈ Finset.Icc 0 r,
        (r.choose k : ℤ) * (a : ℤ) ^ k * (∑ i ∈ Finset.range d, (i : ℤ) ^ k) *
          (∑ j ∈ Finset.range b, u j ^ (r - k))) =
      (∑ k ∈ Finset.Icc 0 r,
        if k = r then (r.choose k : ℤ) * (a : ℤ) ^ k * faulhaberSum k (d - 1) else 0) +
      ∑ k ∈ Finset.Icc 0 r,
        (r.choose k : ℤ) * (a : ℤ) ^ k * faulhaberSum k (d - 1) * floorPowerSum (r - k) b a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hfaul k, hinner k hk, mul_add]
    split_ifs <;> ring
  rw [hrewrite, Finset.sum_ite_eq' (Finset.Icc 0 r) r
    (fun k ↦ (r.choose k : ℤ) * (a : ℤ) ^ k * faulhaberSum k (d - 1))]
  simp [Finset.mem_Icc.mpr ⟨Nat.zero_le r, le_rfl⟩]

/-- Greatest-common-divisor decomposition of $\mathbf{S}_r(n, m)$ for positive integers $n, m, r$,
expressing $\mathbf{S}_r(n, m)$ in terms of Faulhaber sums up to $\gcd(n, m) - 1$ and the coprime
floor-power sums $\mathbf{S}_{r-k}(n / \gcd(n, m), m / \gcd(n, m))$. -/
theorem floorPowerSum_gcd_decomp {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) :
    floorPowerSum r n m =
      ((m / n.gcd m : ℕ) : ℤ) ^ r * faulhaberSum r (n.gcd m - 1) +
        ∑ k ∈ Finset.Icc 0 r,
          (r.choose k : ℤ) * ((m / n.gcd m : ℕ) : ℤ) ^ k *
            faulhaberSum k (n.gcd m - 1) *
            floorPowerSum (r - k) (n / n.gcd m) (m / n.gcd m) := by
  have hd : 0 < n.gcd m := Nat.gcd_pos_of_pos_right n hm
  have hb : 0 < n / n.gcd m := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) hd
  have hn_eq : n.gcd m * (n / n.gcd m) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hm_eq : n.gcd m * (m / n.gcd m) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  simpa only [hn_eq, hm_eq] using floorPowerSum_mul_decomp (a := m / n.gcd m) hd hb hr

/-! ### Closed-form formulas for $\mathbf{S}_0$ and $\mathbf{S}_1$ -/

/-- For $0 < b$ and any $a \in \mathbb{N}$, the degree-zero floor-power sum satisfies
$\mathbf{S}_0(b, a) = b - 1$. -/
theorem floorPowerSum_zero_eq {b : ℕ} (hb : 0 < b) (a : ℕ) :
    floorPowerSum 0 b a = (b : ℤ) - 1 := by
  rw [floorPowerSum_def]
  simp only [pow_zero, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  omega

/-- Cleared-denominator closed form $2\,\mathbf{S}_1(b, a) = (a - 1)(b - 1)$ for positive coprime
integers $a$ and $b$. -/
theorem floorPowerSum_one_coprime_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    2 * floorPowerSum 1 b a = ((a : ℤ) - 1) * ((b : ℤ) - 1) := by
  have hrel := floorPowerSum_coprime_binomial_rel ha hb hab 1
  rw [show Finset.Icc (0 : ℕ) 1 = {0, 1} by decide, Finset.sum_pair (by decide),
    floorPowerSum_zero_eq hb a] at hrel
  norm_num [Nat.choose] at hrel
  linarith

/-- Real closed form $\mathbf{S}_1(b, a) = (a - 1)(b - 1) / 2$ for positive coprime integers
$a$ and $b$. -/
theorem floorPowerSum_one_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 1 b a : ℝ) = ((a : ℝ) - 1) * ((b : ℝ) - 1) / 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (floorPowerSum_one_coprime_mul ha hb hab)
  push_cast at h; linarith

/-- Cleared-denominator closed form
$2\,\mathbf{S}_1(n, m) = (m - 1)(n - 1) + (\gcd(n, m) - 1)$ for positive integers $n$ and $m$. -/
theorem floorPowerSum_one_eq_mul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    2 * floorPowerSum 1 n m = ((m : ℤ) - 1) * ((n : ℤ) - 1) + ((n.gcd m : ℤ) - 1) := by
  set d := n.gcd m; set b := n / d; set a := m / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m hn
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) hd
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hd
  have hab : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hd).symm
  have hdecomp := floorPowerSum_gcd_decomp hn hm Nat.one_pos
  change floorPowerSum 1 n m = (a : ℤ) ^ 1 * faulhaberSum 1 (d - 1) +
    ∑ k ∈ Finset.Icc 0 1, ((1 : ℕ).choose k : ℤ) * (a : ℤ) ^ k * faulhaberSum k (d - 1) *
      floorPowerSum (1 - k) b a at hdecomp
  rw [show Finset.Icc (0 : ℕ) 1 = {0, 1} by decide, Finset.sum_pair (by decide)] at hdecomp
  norm_num [Nat.choose] at hdecomp
  have hnZ : (d : ℤ) * (b : ℤ) = (n : ℤ) :=
    by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hmZ : (d : ℤ) * (a : ℤ) = (m : ℤ) :=
    by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hstep : 2 * floorPowerSum 1 n m = (a : ℤ) * (2 * faulhaberSum 1 (d - 1)) +
      faulhaberSum 0 (d - 1) * (2 * floorPowerSum 1 b a) +
      (a : ℤ) * (2 * faulhaberSum 1 (d - 1)) * floorPowerSum 0 b a := by linarith
  rw [hstep, faulhaberSum_zero_pred hd, faulhaberSum_one_pred_mul hd,
    floorPowerSum_zero_eq hb a, floorPowerSum_one_coprime_mul ha hb hab]
  calc
    (a : ℤ) * (((d : ℤ) - 1) * (d : ℤ)) + (d : ℤ) * (((a : ℤ) - 1) * ((b : ℤ) - 1)) +
        (a : ℤ) * (((d : ℤ) - 1) * (d : ℤ)) * ((b : ℤ) - 1)
      = ((d : ℤ) * (a : ℤ) - 1) * ((d : ℤ) * (b : ℤ) - 1) + ((d : ℤ) - 1) := by ring
    _ = ((m : ℤ) - 1) * ((n : ℤ) - 1) + ((d : ℤ) - 1) := by rw [hmZ, hnZ]

/-- Real closed form $\mathbf{S}_1(n, m) = (m - 1)(n - 1) / 2 + (\gcd(n, m) - 1) / 2$ for positive
integers $n$ and $m$. -/
theorem floorPowerSum_one_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (floorPowerSum 1 n m : ℝ) =
      ((m : ℝ) - 1) * ((n : ℝ) - 1) / 2 + ((n.gcd m : ℝ) - 1) / 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (floorPowerSum_one_eq_mul hn hm)
  push_cast at h; linarith

end Papers.arxiv_2507_11666

end
