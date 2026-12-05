module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Aritra Mitra, Lintao Ye,
   Vijay Gupta, "Power-Constrained Policy Gradient Methods for LQR", arXiv:2507.15806,
   https://arxiv.org/abs/2507.15806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Water-Filling Reciprocal Optimization and CtG Power Allocation

This module formalizes in Lean with standard axioms the constrained reciprocal-sum optimization
problem and the Constant-then-Geometric (`CtG`) and purely geometric transmission power allocation
schemes for finite-horizon gradient descent over noisy analog channels.

Minimizing $\sum_{i=0}^{n-1} a_i / w_i$ over $w_i > 0$, $w_i \ge C_L \ge 0$, and $\sum_i w_i \le K$
for monotone $a_i > 0$ ($n C_L \le K$) admits a minimum threshold $j^\star$ with $w_i^\star = C_L$
for $i < j^\star$ and $w_i^\star \propto \sqrt{a_i}$ for $i \ge j^\star$. Setting $C_L = 0$ covers
arbitrary $a_i > 0$, and setting $a_t = \gamma_{\mu\eta}^{2(T - 1 - t)}$ yields `CtG` and geometric
power schedules with switch characterization, budget tightness, noise sums, and optimality.

## Main declarations

* `Papers.arxiv_2507_15806.reciprocalObj`, `Papers.arxiv_2507_15806.IsFeasibleWeight`,
  `Papers.arxiv_2507_15806.IsPosFeasibleWeight`: objective and feasibility predicates.
* `Papers.arxiv_2507_15806.optLambda`, `Papers.arxiv_2507_15806.optThresholdIdx`,
  `Papers.arxiv_2507_15806.optWeight`: water-filling KKT multiplier, threshold, and weights
  (`optWeight_isPosFeasibleWeight`, `reciprocalObj_optWeight`, `optWeight_le_reciprocalObj`).
* `Papers.arxiv_2507_15806.geomOptWeight`: unconstrained-lower-bound optimal weights
  (`sq_sum_sqrt_div_le_reciprocalObj`, `optWeight_zero_lower`).
* `Papers.arxiv_2507_15806.SatisfiesAvgPower`, `Papers.arxiv_2507_15806.contrFactor`,
  `Papers.arxiv_2507_15806.geomPowerSq`, `Papers.arxiv_2507_15806.geomPower`,
  `Papers.arxiv_2507_15806.ctgSwitchIdx`, `Papers.arxiv_2507_15806.ctgPowerSq`,
  `Papers.arxiv_2507_15806.ctgPower`: power schedules, `ctgSwitchIdx_eq_iff`, and
  `sq_sum_contrFactor_div_le`.

## Source correspondence

* `arXiv:2507.15806v1`, Eq. (2): `SatisfiesAvgPower`.
* `arXiv:2507.15806v1`, Allocation Scheme 2: `contrFactor`, `geomPowerSq`, `geomPower`,
  `ctgSwitchIdx`, `ctgPowerSq`, `ctgPower`, `ctgSwitchIdx_eq_iff`, `sq_sum_contrFactor_div_le`.
* `arXiv:2507.15806v1`, Appendix A, Lemma 2: `reciprocalObj`, `IsFeasibleWeight`,
  `IsPosFeasibleWeight`, `optLambda`, `optThresholdIdx`, `optWeight`, `reciprocalObj_optWeight`,
  `optWeight_le_reciprocalObj`, `optWeight_le_reciprocalObj_of_isFeasibleWeight`.
* `arXiv:2507.15806v1`, Appendix A, Corollary 1: `geomOptWeight`, `reciprocalObj_geomOptWeight`,
  `sq_sum_sqrt_div_le_reciprocalObj`, `optThresholdIdx_zero`, `optWeight_zero_lower`.
-/

@[expose] public section

namespace Papers.arxiv_2507_15806

/-! ### Constrained Reciprocal Sum Minimization -/

/-- Weighted reciprocal-sum objective $\sum_{i=0}^{n-1} a_i / w_i$ for `a w : Fin n → ℝ`. -/
noncomputable def reciprocalObj (n : ℕ) (a w : Fin n → ℝ) : ℝ := ∑ i : Fin n, a i / w i
/-- Unfolding identity for `reciprocalObj`. -/
theorem reciprocalObj_def (n : ℕ) (a w : Fin n → ℝ) :
    reciprocalObj n a w = ∑ i : Fin n, a i / w i := rfl
/-- Over an empty index set, `reciprocalObj` evaluates to zero. -/
@[simp, grind =] theorem reciprocalObj_zero (a w : Fin 0 → ℝ) : reciprocalObj 0 a w = 0 := by
  simp [reciprocalObj]
/-- With zero numerators, `reciprocalObj` evaluates to zero. -/
@[simp, grind =] theorem reciprocalObj_zero_left (n : ℕ) (w : Fin n → ℝ) :
    reciprocalObj n 0 w = 0 := by simp [reciprocalObj]
/-- Nonnegativity of `reciprocalObj` for nonnegative numerators and denominators. -/
theorem reciprocalObj_nonneg {n : ℕ} {a w : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i) : 0 ≤ reciprocalObj n a w :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (ha i) (hw i)

/-- Budget and pointwise lower-bound feasibility $\sum_i w_i \le K$ and $\forall i, C_L \le w_i$. -/
def IsFeasibleWeight (n : ℕ) (K C_L : ℝ) (w : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, w i ≤ K) ∧ ∀ i : Fin n, C_L ≤ w i
/-- Unfolding identity for `IsFeasibleWeight`. -/
theorem isFeasibleWeight_def (n : ℕ) (K C_L : ℝ) (w : Fin n → ℝ) :
    IsFeasibleWeight n K C_L w = ((∑ i : Fin n, w i ≤ K) ∧ ∀ i : Fin n, C_L ≤ w i) := rfl
/-- Equivalence unfolding `IsFeasibleWeight` into budget and lower-bound conditions. -/
@[simp, grind =] theorem isFeasibleWeight_iff {n : ℕ} {K C_L : ℝ} {w : Fin n → ℝ} :
    IsFeasibleWeight n K C_L w ↔ (∑ i : Fin n, w i ≤ K) ∧ ∀ i : Fin n, C_L ≤ w i := Iff.rfl

/-- Strictly positive budget and lower-bound feasibility ($w_i > 0$, $\sum_i w_i \le K$,
$w_i \ge C_L$), avoiding division-by-zero degeneracy when $C_L = 0$. -/
def IsPosFeasibleWeight (n : ℕ) (K C_L : ℝ) (w : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < w i) ∧ (∑ i : Fin n, w i ≤ K) ∧ ∀ i : Fin n, C_L ≤ w i
/-- Unfolding identity for `IsPosFeasibleWeight`. -/
theorem isPosFeasibleWeight_def (n : ℕ) (K C_L : ℝ) (w : Fin n → ℝ) :
    IsPosFeasibleWeight n K C_L w =
      ((∀ i : Fin n, 0 < w i) ∧ (∑ i : Fin n, w i ≤ K) ∧ ∀ i : Fin n, C_L ≤ w i) := rfl
/-- Equivalence unfolding `IsPosFeasibleWeight` into positivity, budget, and lower bounds. -/
@[simp, grind =] theorem isPosFeasibleWeight_iff {n : ℕ} {K C_L : ℝ} {w : Fin n → ℝ} :
    IsPosFeasibleWeight n K C_L w ↔
      (∀ i : Fin n, 0 < w i) ∧ (∑ i : Fin n, w i ≤ K) ∧ ∀ i : Fin n, C_L ≤ w i := Iff.rfl
/-- Every positively feasible weight vector satisfies `IsFeasibleWeight`. -/
theorem IsPosFeasibleWeight.isFeasibleWeight {n : ℕ} {K C_L : ℝ} {w : Fin n → ℝ}
    (hw : IsPosFeasibleWeight n K C_L w) : IsFeasibleWeight n K C_L w := hw.2
/-- When $C_L > 0$, `IsFeasibleWeight` and `IsPosFeasibleWeight` coincide. -/
theorem isFeasibleWeight_iff_isPosFeasibleWeight {n : ℕ} {K C_L : ℝ} {w : Fin n → ℝ}
    (hCL : 0 < C_L) : IsFeasibleWeight n K C_L w ↔ IsPosFeasibleWeight n K C_L w :=
  ⟨fun ⟨hsum, hlb⟩ ↦ ⟨fun i ↦ hCL.trans_le (hlb i), hsum, hlb⟩, fun h ↦ h.2⟩
/-- Necessary budget condition $n C_L \le K$ for existence of a feasible weight vector. -/
theorem IsFeasibleWeight.mul_le_budget {n : ℕ} {K C_L : ℝ} {w : Fin n → ℝ}
    (hw : IsFeasibleWeight n K C_L w) : (n : ℝ) * C_L ≤ K := by
  calc (n : ℝ) * C_L = ∑ _i : Fin n, C_L := by simp
    _ ≤ ∑ i : Fin n, w i := Finset.sum_le_sum fun i _ ↦ hw.2 i
    _ ≤ K := hw.1

/-- Candidate KKT multiplier $\lambda(j) = ((\sum_{i \ge j} \sqrt{a_i}) / (K - j C_L))^2$. -/
noncomputable def optLambda (n : ℕ) (a : Fin n → ℝ) (K C_L : ℝ) (j : Fin n) : ℝ :=
  ((∑ i ∈ Finset.Ici j, √(a i)) / (K - (j : ℝ) * C_L)) ^ 2
/-- Unfolding identity for `optLambda`. -/
theorem optLambda_def (n : ℕ) (a : Fin n → ℝ) (K C_L : ℝ) (j : Fin n) :
    optLambda n a K C_L j = ((∑ i ∈ Finset.Ici j, √(a i)) / (K - (j : ℝ) * C_L)) ^ 2 := rfl
/-- Evaluation of `optLambda` at zero lower bound $C_L = 0$. -/
@[simp, grind =] theorem optLambda_zero_lower (n : ℕ) (a : Fin n → ℝ) (K : ℝ) (j : Fin n) :
    optLambda n a K 0 j = ((∑ i ∈ Finset.Ici j, √(a i)) / K) ^ 2 := by simp [optLambda]
/-- Nonnegativity of the candidate multiplier `optLambda`. -/
theorem optLambda_nonneg (n : ℕ) (a : Fin n → ℝ) (K C_L : ℝ) (j : Fin n) :
    0 ≤ optLambda n a K C_L j := sq_nonneg _

private lemma residual_budget_pos {n : ℕ} {K C_L : ℝ}
    (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) (j : Fin n) :
    0 < K - (j : ℝ) * C_L := by
  rcases hCL.eq_or_lt with rfl | hCL_pos
  · simpa using hK
  · linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr j.isLt : (j : ℝ) < n) hCL_pos]
private lemma tail_sqrt_sum_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (j : Fin n) :
    0 < ∑ i ∈ Finset.Ici j, √(a i) :=
  Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (ha i)) ⟨j, Finset.mem_Ici.mpr le_rfl⟩

/-- Strict positivity of `optLambda` when $a_i > 0$, $C_L \ge 0$, $K > 0$, and $n C_L \le K$. -/
theorem optLambda_pos {n : ℕ} {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) (j : Fin n) :
    0 < optLambda n a K C_L j :=
  pow_pos (div_pos (tail_sqrt_sum_pos ha j) (residual_budget_pos hCL hK hfeas j)) 2

private lemma sqrt_div_optLambda_eq {n : ℕ} {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) (i j : Fin n) :
    √(a i / optLambda n a K C_L j) =
      (√(a i) / ∑ k ∈ Finset.Ici j, √(a k)) * (K - (j : ℝ) * C_L) := by
  have hpos := div_pos (tail_sqrt_sum_pos ha j) (residual_budget_pos hCL hK hfeas j)
  rw [Real.sqrt_div (ha i).le, optLambda_def, Real.sqrt_sq hpos.le, div_div_eq_mul_div,
    mul_div_right_comm]
private lemma le_sqrt_div_optLambda_last {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) :
    let jLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    C_L ≤ √(a jLast / optLambda n a K C_L jLast) := by
  intro jLast; rw [sqrt_div_optLambda_eq ha hCL hK hfeas jLast jLast]
  have hIci : Finset.Ici jLast = {jLast} := by
    ext k; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, jLast]; omega
  have hjval : (jLast : ℝ) = (n : ℝ) - 1 := by
    change ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1; rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  rw [hIci, Finset.sum_singleton, div_self (Real.sqrt_pos.mpr (ha jLast)).ne', one_mul, hjval]
  linarith

/-- Existence of a valid threshold $j$ with $C_L \le \sqrt{a_j / \lambda(j)}$. -/
theorem exists_valid_optLambda_threshold {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) :
    ∃ j : Fin n, C_L ≤ √(a j / optLambda n a K C_L j) :=
  ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, le_sqrt_div_optLambda_last ha hCL hK hfeas⟩

/-- Minimum threshold index $j^\star$ satisfying $C_L \le \sqrt{a_j / \lambda(j)}$. -/
noncomputable def optThresholdIdx (n : ℕ) [NeZero n] (a : Fin n → ℝ) (K C_L : ℝ) : Fin n :=
  let p : Fin n → Prop := fun j ↦ C_L ≤ √(a j / optLambda n a K C_L j)
  let S : Finset (Fin n) := @Finset.filter (Fin n) p (Classical.decPred p) Finset.univ
  if hS : S.Nonempty then S.min' hS else ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
/-- The index `optThresholdIdx` satisfies $C_L \le \sqrt{a_{j^\star} / \lambda(j^\star)}$. -/
theorem le_sqrt_div_optLambda_optThresholdIdx {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) :
    let jStar := optThresholdIdx n a K C_L
    C_L ≤ √(a jStar / optLambda n a K C_L jStar) := by
  dsimp only [optThresholdIdx]; split_ifs with hS
  · exact ((@Finset.mem_filter (Fin n) _ _ Finset.univ _).mp (Finset.min'_mem _ hS)).2
  · exact absurd ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩,
      (@Finset.mem_filter (Fin n) _ _ Finset.univ _).mpr
        ⟨Finset.mem_univ _, le_sqrt_div_optLambda_last ha hCL hK hfeas⟩⟩ hS
/-- Minimality: if $C_L \le \sqrt{a_j / \lambda(j)}$, then `optThresholdIdx ≤ j`. -/
theorem optThresholdIdx_le {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ} {j : Fin n}
    (hj : C_L ≤ √(a j / optLambda n a K C_L j)) : optThresholdIdx n a K C_L ≤ j := by
  dsimp only [optThresholdIdx]
  have hjS := (@Finset.mem_filter (Fin n) (fun k ↦ C_L ≤ √(a k / optLambda n a K C_L k))
    (Classical.decPred _) Finset.univ j).mpr ⟨Finset.mem_univ j, hj⟩
  split_ifs with hS
  · exact Finset.min'_le _ j hjS
  · exact absurd ⟨j, hjS⟩ hS
/-- Every index strictly below `optThresholdIdx` violates the threshold inequality. -/
theorem sqrt_div_optLambda_lt_of_lt_optThresholdIdx {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {K C_L : ℝ} {j : Fin n} (hj : j < optThresholdIdx n a K C_L) :
    √(a j / optLambda n a K C_L j) < C_L := by
  by_contra hge; exact not_le_of_gt hj (optThresholdIdx_le (not_lt.mp hge))
/-- Exact minimality characterization of `optThresholdIdx`. -/
theorem optThresholdIdx_eq_iff {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) (j₀ : Fin n) :
    optThresholdIdx n a K C_L = j₀ ↔
      C_L ≤ √(a j₀ / optLambda n a K C_L j₀) ∧
        ∀ j < j₀, √(a j / optLambda n a K C_L j) < C_L := by
  refine ⟨?_, fun ⟨hj₀, hlt⟩ ↦ le_antisymm (optThresholdIdx_le hj₀) ?_⟩
  · rintro rfl
    exact ⟨le_sqrt_div_optLambda_optThresholdIdx ha hCL hK hfeas,
      fun _ hj ↦ sqrt_div_optLambda_lt_of_lt_optThresholdIdx hj⟩
  · by_contra hgt
    exact not_le_of_gt (hlt _ (not_le.mp hgt))
      (le_sqrt_div_optLambda_optThresholdIdx ha hCL hK hfeas)
/-- At lower bound $C_L = 0$, the threshold index `optThresholdIdx` is `0`. -/
@[simp, grind =] theorem optThresholdIdx_zero (n : ℕ) [NeZero n] (a : Fin n → ℝ) (K : ℝ) :
    optThresholdIdx n a K 0 = 0 :=
  le_antisymm (optThresholdIdx_le (Real.sqrt_nonneg _)) (Fin.zero_le _)

/-- Water-filling optimal weight vector: $C_L$ below `optThresholdIdx` and
$\sqrt{a_i / \lambda(j^\star)}$ from `optThresholdIdx` onward. -/
noncomputable def optWeight (n : ℕ) [NeZero n] (a : Fin n → ℝ) (K C_L : ℝ) (i : Fin n) : ℝ :=
  let jStar := optThresholdIdx n a K C_L
  if i < jStar then C_L else √(a i / optLambda n a K C_L jStar)
/-- Unfolding identity for `optWeight`. -/
theorem optWeight_def (n : ℕ) [NeZero n] (a : Fin n → ℝ) (K C_L : ℝ) (i : Fin n) :
    optWeight n a K C_L i =
      if i < optThresholdIdx n a K C_L then C_L
      else √(a i / optLambda n a K C_L (optThresholdIdx n a K C_L)) := rfl
/-- Below `optThresholdIdx`, `optWeight` equals the lower bound $C_L$. -/
theorem optWeight_of_lt {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ} {i : Fin n}
    (hi : i < optThresholdIdx n a K C_L) : optWeight n a K C_L i = C_L := by
  rw [optWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
/-- At or above `optThresholdIdx`, `optWeight` equals $\sqrt{a_i / \lambda(j^\star)}$. -/
theorem optWeight_of_le {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ} {i : Fin n}
    (hi : optThresholdIdx n a K C_L ≤ i) :
    optWeight n a K C_L i =
      √(a i / optLambda n a K C_L (optThresholdIdx n a K C_L)) := by
  rw [optWeight_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hi)]
/-- Normalized-residual formula for `optWeight` on $i \ge j^\star$, free of multiplier division. -/
theorem optWeight_of_le_eq_mul {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ} {i : Fin n}
    (ha : ∀ k, 0 < a k) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K)
    (hi : optThresholdIdx n a K C_L ≤ i) :
    optWeight n a K C_L i =
      (√(a i) / ∑ k ∈ Finset.Ici (optThresholdIdx n a K C_L), √(a k)) *
        (K - (optThresholdIdx n a K C_L : ℝ) * C_L) := by
  rw [optWeight_of_le hi, sqrt_div_optLambda_eq ha hCL hK hfeas]
/-- Strict positivity of every coordinate of `optWeight`. -/
theorem optWeight_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) (i : Fin n) :
    0 < optWeight n a K C_L i := by
  by_cases hi : i < optThresholdIdx n a K C_L
  · rw [optWeight_of_lt hi]
    exact (Real.sqrt_nonneg _).trans_lt (sqrt_div_optLambda_lt_of_lt_optThresholdIdx hi)
  · rw [optWeight_of_le (not_lt.mp hi)]
    exact Real.sqrt_pos.mpr (div_pos (ha i) (optLambda_pos ha hCL hK hfeas _))

private lemma univ_eq_Iio_union_Ici {n : ℕ} (j : Fin n) :
    (Finset.univ : Finset (Fin n)) = Finset.Iio j ∪ Finset.Ici j := by ext i; simp [lt_or_ge]
private lemma disjoint_Iio_Ici {n : ℕ} (j : Fin n) : Disjoint (Finset.Iio j) (Finset.Ici j) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (Finset.mem_Iio.mp h1) (Finset.mem_Ici.mp h2)
/-- Exact budget tightness $\sum_{i=0}^{n-1} w_i^\star = K$ of `optWeight`. -/
theorem sum_optWeight {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) :
    ∑ i : Fin n, optWeight n a K C_L i = K := by
  let jStar := optThresholdIdx n a K C_L
  rw [univ_eq_Iio_union_Ici jStar, Finset.sum_union (disjoint_Iio_Ici jStar)]
  have hlow : ∑ i ∈ Finset.Iio jStar, optWeight n a K C_L i = (jStar : ℝ) * C_L := by
    rw [Finset.sum_congr rfl fun i hi ↦ optWeight_of_lt (Finset.mem_Iio.mp hi),
      Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have hhigh : ∑ i ∈ Finset.Ici jStar, optWeight n a K C_L i = K - (jStar : ℝ) * C_L := by
    rw [Finset.sum_congr rfl fun i hi ↦
        optWeight_of_le_eq_mul ha hCL hK hfeas (Finset.mem_Ici.mp hi), ← Finset.sum_mul]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [mul_inv_cancel₀ (tail_sqrt_sum_pos ha jStar).ne', one_mul]
  linarith
/-- Pointwise lower bound $C_L \le w_i^\star$ for monotone weight sequences `a`. -/
theorem le_optWeight {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hmono : Monotone a) (hCL : 0 ≤ C_L) (hK : 0 < K)
    (hfeas : (n : ℝ) * C_L ≤ K) (i : Fin n) : C_L ≤ optWeight n a K C_L i := by
  let jStar := optThresholdIdx n a K C_L
  by_cases hi : i < jStar
  · rw [optWeight_of_lt hi]
  · have hle : jStar ≤ i := not_lt.mp hi
    rw [optWeight_of_le hle]
    have hdiv := div_le_div_of_nonneg_right (hmono hle) (optLambda_pos ha hCL hK hfeas jStar).le
    exact (le_sqrt_div_optLambda_optThresholdIdx ha hCL hK hfeas).trans (Real.sqrt_le_sqrt hdiv)
/-- Positive feasibility of `optWeight` for monotone positive coefficients `a`. -/
theorem optWeight_isPosFeasibleWeight {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hmono : Monotone a) (hCL : 0 ≤ C_L) (hK : 0 < K)
    (hfeas : (n : ℝ) * C_L ≤ K) : IsPosFeasibleWeight n K C_L (optWeight n a K C_L) :=
  ⟨optWeight_pos ha hCL hK hfeas, (sum_optWeight ha hCL hK hfeas).le,
    le_optWeight ha hmono hCL hK hfeas⟩
/-- Feasibility of `optWeight` for monotone positive coefficients `a`. -/
theorem optWeight_isFeasibleWeight {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hmono : Monotone a) (hCL : 0 ≤ C_L) (hK : 0 < K)
    (hfeas : (n : ℝ) * C_L ≤ K) : IsFeasibleWeight n K C_L (optWeight n a K C_L) :=
  (optWeight_isPosFeasibleWeight ha hmono hCL hK hfeas).isFeasibleWeight

/-- Closed-form evaluation of the reciprocal objective at `optWeight`. -/
theorem reciprocalObj_optWeight {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hCL : 0 ≤ C_L) (hK : 0 < K) (hfeas : (n : ℝ) * C_L ≤ K) :
    let jStar := optThresholdIdx n a K C_L
    reciprocalObj n a (optWeight n a K C_L) =
      (∑ i ∈ Finset.Iio jStar, a i) / C_L +
        (∑ i ∈ Finset.Ici jStar, √(a i)) ^ 2 / (K - (jStar : ℝ) * C_L) := by
  intro jStar
  rw [reciprocalObj_def, univ_eq_Iio_union_Ici jStar, Finset.sum_union (disjoint_Iio_Ici jStar)]
  have hlow : ∑ i ∈ Finset.Iio jStar, a i / optWeight n a K C_L i =
      (∑ i ∈ Finset.Iio jStar, a i) / C_L := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [optWeight_of_lt (Finset.mem_Iio.mp hi)]]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  let S := ∑ k ∈ Finset.Ici jStar, √(a k)
  let B := K - (jStar : ℝ) * C_L
  have hS : S ≠ 0 := (tail_sqrt_sum_pos ha jStar).ne'
  have hB : B ≠ 0 := (residual_budget_pos hCL hK hfeas jStar).ne'
  have hcongr : ∑ i ∈ Finset.Ici jStar, a i / optWeight n a K C_L i =
      ∑ i ∈ Finset.Ici jStar, √(a i) * (S / B) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [optWeight_of_le_eq_mul ha hCL hK hfeas (Finset.mem_Ici.mp hi)]
      change a i / ((√(a i) / S) * B) = √(a i) * (S / B)
      have hsqrt_ne : √(a i) ≠ 0 := (Real.sqrt_pos.mpr (ha i)).ne'
      field_simp; nlinarith [Real.sq_sqrt (ha i).le]
  rw [hlow, hcongr, ← Finset.sum_mul]; change _ + S * (S / B) = _; ring

private lemma div_sq_lt_optLambda_of_lt_optThresholdIdx {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {K C_L : ℝ} (ha : ∀ i, 0 < a i) (hmono : Monotone a) (hCL : 0 ≤ C_L) (hK : 0 < K)
    (hfeas : (n : ℝ) * C_L ≤ K) {r : Fin n} (hr : r < optThresholdIdx n a K C_L) :
    a r / C_L ^ 2 < optLambda n a K C_L (optThresholdIdx n a K C_L) := by
  let jStar := optThresholdIdx n a K C_L
  have hCL_pos : 0 < C_L :=
    (Real.sqrt_nonneg _).trans_lt (sqrt_div_optLambda_lt_of_lt_optThresholdIdx hr)
  have hr_lt : (r : ℕ) < (jStar : ℕ) := Fin.lt_def.mp hr
  let m : Fin n := ⟨(jStar : ℕ) - 1, by omega⟩
  have hm_lt : m < jStar := by rw [Fin.lt_def]; change (jStar : ℕ) - 1 < (jStar : ℕ); omega
  have hr_le_m : r ≤ m := by rw [Fin.le_def]; change (r : ℕ) ≤ (jStar : ℕ) - 1; omega
  have hIci_m : Finset.Ici m = insert m (Finset.Ici jStar) := by
    ext k; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, m]; omega
  have hm_not : m ∉ Finset.Ici jStar := by simp [Finset.mem_Ici, not_le_of_gt hm_lt]
  let S := ∑ k ∈ Finset.Ici jStar, √(a k)
  have hS_pos : 0 < S := tail_sqrt_sum_pos ha jStar
  have hmin_m := sqrt_div_optLambda_lt_of_lt_optThresholdIdx hm_lt
  rw [sqrt_div_optLambda_eq ha hCL hK hfeas m m, hIci_m, Finset.sum_insert hm_not] at hmin_m
  have hmul_lt : √(a m) * (K - (m : ℝ) * C_L) < C_L * (√(a m) + S) := by
    rwa [div_mul_eq_mul_div, div_lt_iff₀ (add_pos (Real.sqrt_pos.mpr (ha m)) hS_pos)] at hmin_m
  have hjStar_cast : (jStar : ℝ) = (m : ℝ) + 1 := by
    have hnat : (jStar : ℕ) = (m : ℕ) + 1 := by change (jStar : ℕ) = ((jStar : ℕ) - 1) + 1; omega
    exact_mod_cast hnat
  let B := K - (jStar : ℝ) * C_L
  have hB_pos : 0 < B := residual_budget_pos hCL hK hfeas jStar
  have ham_B_eq : √(a m) * B = √(a m) * (K - (m : ℝ) * C_L) - C_L * √(a m) := by
    dsimp only [B]; rw [hjStar_cast]; ring
  have har_B : √(a r) * B < C_L * S :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hmono hr_le_m)) hB_pos.le).trans_lt
      (by linarith)
  have har_div : √(a r) < C_L * (S / B) := by
    rw [← mul_div_assoc]; exact (lt_div_iff₀ hB_pos).mpr har_B
  have hsq_lt : (√(a r)) ^ 2 < (C_L * (S / B)) ^ 2 :=
    pow_lt_pow_left₀ har_div (Real.sqrt_nonneg _) (by norm_num)
  rw [Real.sq_sqrt (ha r).le, mul_pow] at hsq_lt
  rw [div_lt_iff₀ (pow_pos hCL_pos 2), optLambda_def]; linarith

private lemma reciprocal_tangent_le {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) :
    c / y + (c / y ^ 2) * (y - x) ≤ c / x := by
  have hpos : 0 < x * y ^ 2 := mul_pos hx (pow_pos hy 2)
  have hdiff : (c / x - (c / y + (c / y ^ 2) * (y - x))) * (x * y ^ 2) = c * (x - y) ^ 2 := by
    field_simp; ring
  have hnn : 0 ≤ (c / x - (c / y + (c / y ^ 2) * (y - x))) * (x * y ^ 2) :=
    hdiff ▸ mul_nonneg hc (sq_nonneg _)
  linarith [nonneg_of_mul_nonneg_left hnn hpos]

/-- Global optimality of `optWeight` over all positively feasible weight vectors `w` when `a` is
positive and monotone. -/
theorem optWeight_le_reciprocalObj {n : ℕ} [NeZero n] {a w : Fin n → ℝ} {K C_L : ℝ}
    (ha : ∀ i, 0 < a i) (hmono : Monotone a) (hCL : 0 ≤ C_L) (hK : 0 < K)
    (hfeas : (n : ℝ) * C_L ≤ K) (hw : IsPosFeasibleWeight n K C_L w) :
    reciprocalObj n a (optWeight n a K C_L) ≤ reciprocalObj n a w := by
  rcases hw with ⟨hw_pos, hw_sum, hw_lb⟩
  let jStar := optThresholdIdx n a K C_L
  let wStar := optWeight n a K C_L
  let lam := optLambda n a K C_L jStar
  have hlam_pos : 0 < lam := optLambda_pos ha hCL hK hfeas jStar
  have hpt : ∀ i : Fin n, a i / wStar i + lam * (wStar i - w i) ≤ a i / w i := fun i ↦ by
    have htan := reciprocal_tangent_le (ha i).le (hw_pos i) (optWeight_pos ha hCL hK hfeas i)
    have hterm : lam * (wStar i - w i) ≤ (a i / wStar i ^ 2) * (wStar i - w i) := by
      by_cases hi : i < jStar
      · have hwStar : wStar i = C_L := optWeight_of_lt hi
        rw [hwStar]
        have hlt := (div_sq_lt_optLambda_of_lt_optThresholdIdx ha hmono hCL hK hfeas hi).le
        linarith [mul_le_mul_of_nonneg_right hlt (sub_nonneg.mpr (hw_lb i))]
      · have hwStar : wStar i = √(a i / lam) := optWeight_of_le (not_lt.mp hi)
        have hsq : wStar i ^ 2 = a i / lam := by
          rw [hwStar, Real.sq_sqrt (div_pos (ha i) hlam_pos).le]
        rw [hsq, div_div_cancel₀ (ha i).ne']
    linarith
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_optWeight ha hCL hK hfeas] at hsum_ineq
  have hbudget : 0 ≤ lam * (K - ∑ i : Fin n, w i) :=
    mul_nonneg hlam_pos.le (sub_nonneg.mpr hw_sum)
  rw [reciprocalObj_def, reciprocalObj_def]; linarith

/-- Global optimality of `optWeight` over all `IsFeasibleWeight` vectors when $C_L > 0$. -/
theorem optWeight_le_reciprocalObj_of_isFeasibleWeight {n : ℕ} [NeZero n] {a w : Fin n → ℝ}
    {K C_L : ℝ} (ha : ∀ i, 0 < a i) (hmono : Monotone a) (hCL : 0 < C_L)
    (hw : IsFeasibleWeight n K C_L w) :
    reciprocalObj n a (optWeight n a K C_L) ≤ reciprocalObj n a w := by
  have hfeas : (n : ℝ) * C_L ≤ K := hw.mul_le_budget
  have hK : 0 < K := (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hCL).trans_le hfeas
  exact optWeight_le_reciprocalObj ha hmono hCL.le hK hfeas
    ((isFeasibleWeight_iff_isPosFeasibleWeight hCL).mp hw)

/-- Specialization of `optWeight_le_reciprocalObj` to strictly increasing positive weights. -/
theorem optWeight_le_reciprocalObj_of_strictMono {n : ℕ} [NeZero n] {a w : Fin n → ℝ}
    {K C_L : ℝ} (ha : ∀ i, 0 < a i) (hmono : StrictMono a) (hCL : 0 ≤ C_L) (hK : 0 < K)
    (hfeas : (n : ℝ) * C_L ≤ K) (hw : IsPosFeasibleWeight n K C_L w) :
    reciprocalObj n a (optWeight n a K C_L) ≤ reciprocalObj n a w :=
  optWeight_le_reciprocalObj ha hmono.monotone hCL hK hfeas hw

/-! ### Unconstrained Lower-Bound Specialization -/

/-- Optimal weight vector $w_i^\star = K \frac{\sqrt{a_i}}{\sum_k \sqrt{a_k}}$ for minimizing
$\sum_i a_i / w_i$ subject to $w_i > 0$ and $\sum_i w_i \le K$, without monotonicity of `a`. -/
noncomputable def geomOptWeight (n : ℕ) (a : Fin n → ℝ) (K : ℝ) (i : Fin n) : ℝ :=
  K * (√(a i) / ∑ k : Fin n, √(a k))
/-- Unfolding identity for `geomOptWeight`. -/
theorem geomOptWeight_def (n : ℕ) (a : Fin n → ℝ) (K : ℝ) (i : Fin n) :
    geomOptWeight n a K i = K * (√(a i) / ∑ k : Fin n, √(a k)) := rfl
/-- At zero total budget, `geomOptWeight` vanishes. -/
@[simp, grind =] theorem geomOptWeight_zero_budget (n : ℕ) (a : Fin n → ℝ) (i : Fin n) :
    geomOptWeight n a 0 i = 0 := by simp [geomOptWeight]

private lemma univ_sqrt_sum_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    0 < ∑ k : Fin n, √(a k) :=
  Finset.sum_pos (fun k _ ↦ Real.sqrt_pos.mpr (ha k)) Finset.univ_nonempty

/-- Strict positivity of `geomOptWeight` for positive coefficients and positive budget $K > 0$. -/
theorem geomOptWeight_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K : ℝ}
    (ha : ∀ i, 0 < a i) (hK : 0 < K) (i : Fin n) : 0 < geomOptWeight n a K i :=
  mul_pos hK (div_pos (Real.sqrt_pos.mpr (ha i)) (univ_sqrt_sum_pos ha))

/-- Exact budget sum $\sum_{i=0}^{n-1} w_i^\star = K$ for `geomOptWeight`. -/
theorem sum_geomOptWeight {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (K : ℝ) :
    ∑ i : Fin n, geomOptWeight n a K i = K := by
  simp only [geomOptWeight_def, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [mul_inv_cancel₀ (univ_sqrt_sum_pos ha).ne', mul_one]

/-- Positive feasibility of `geomOptWeight` with lower bound $C_L = 0$. -/
theorem geomOptWeight_isPosFeasibleWeight {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K : ℝ}
    (ha : ∀ i, 0 < a i) (hK : 0 < K) : IsPosFeasibleWeight n K 0 (geomOptWeight n a K) :=
  ⟨geomOptWeight_pos ha hK, (sum_geomOptWeight ha K).le, fun i ↦ (geomOptWeight_pos ha hK i).le⟩

/-- Closed-form minimum objective value $(\sum_i \sqrt{a_i})^2 / K$ achieved by `geomOptWeight`. -/
theorem reciprocalObj_geomOptWeight {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K : ℝ}
    (ha : ∀ i, 0 < a i) (hK : 0 < K) :
    reciprocalObj n a (geomOptWeight n a K) = (∑ i : Fin n, √(a i)) ^ 2 / K := by
  rw [reciprocalObj_def]
  let S := ∑ k : Fin n, √(a k)
  have hS : S ≠ 0 := (univ_sqrt_sum_pos ha).ne'
  have hK_ne : K ≠ 0 := hK.ne'
  have hcongr : ∑ i : Fin n, a i / geomOptWeight n a K i = ∑ i : Fin n, √(a i) * (S / K) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [geomOptWeight_def]; change a i / (K * (√(a i) / S)) = √(a i) * (S / K)
      have hsqrt_ne : √(a i) ≠ 0 := (Real.sqrt_pos.mpr (ha i)).ne'
      field_simp; nlinarith [Real.sq_sqrt (ha i).le]
  rw [hcongr, ← Finset.sum_mul]; change S * (S / K) = S ^ 2 / K; ring

/-- Sharp lower bound $(\sum_i \sqrt{a_i})^2 / K \le \sum_i a_i / w_i$ for arbitrary positive
weights $a_i > 0$ (without monotonicity) and positive weights $w_i > 0$ with $\sum_i w_i \le K$. -/
theorem sq_sum_sqrt_div_le_reciprocalObj {n : ℕ} [NeZero n] {a w : Fin n → ℝ} {K : ℝ}
    (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin n, w i ≤ K) :
    (∑ i : Fin n, √(a i)) ^ 2 / K ≤ reciprocalObj n a w := by
  have hK : 0 < K := (Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty).trans_le hsum
  let wStar := geomOptWeight n a K
  let S := ∑ k : Fin n, √(a k)
  let lam := (S / K) ^ 2
  have hpt : ∀ i : Fin n, a i / wStar i + lam * (wStar i - w i) ≤ a i / w i := fun i ↦ by
    have htan := reciprocal_tangent_le (ha i).le (hw i) (geomOptWeight_pos ha hK i)
    have hcoeff : a i / wStar i ^ 2 = lam := by
      dsimp only [wStar, lam]; rw [geomOptWeight_def]
      change a i / (K * (√(a i) / S)) ^ 2 = (S / K) ^ 2
      have hsqrt_ne : √(a i) ≠ 0 := (Real.sqrt_pos.mpr (ha i)).ne'
      have hS_ne : S ≠ 0 := (univ_sqrt_sum_pos ha).ne'
      have hK_ne : K ≠ 0 := hK.ne'
      field_simp; nlinarith [Real.sq_sqrt (ha i).le]
    rwa [hcoeff] at htan
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_geomOptWeight ha K] at hsum_ineq
  have hbudget : 0 ≤ lam * (K - ∑ i : Fin n, w i) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsum)
  have hval : ∑ i : Fin n, a i / wStar i = S ^ 2 / K := by
    rw [← reciprocalObj_def, reciprocalObj_geomOptWeight ha hK]
  rw [reciprocalObj_def]; linarith

/-- Global optimality of `geomOptWeight` over positive weight vectors with budget at most `K`. -/
theorem geomOptWeight_le_reciprocalObj {n : ℕ} [NeZero n] {a w : Fin n → ℝ} {K : ℝ}
    (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin n, w i ≤ K) :
    reciprocalObj n a (geomOptWeight n a K) ≤ reciprocalObj n a w := by
  have hK : 0 < K := (Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty).trans_le hsum
  rw [reciprocalObj_geomOptWeight ha hK]; exact sq_sum_sqrt_div_le_reciprocalObj ha hw hsum
/-- At lower bound $C_L = 0$, the water-filling solution `optWeight` equals `geomOptWeight`. -/
theorem optWeight_zero_lower {n : ℕ} [NeZero n] {a : Fin n → ℝ} {K : ℝ}
    (ha : ∀ i, 0 < a i) (hK : 0 < K) : optWeight n a K 0 = geomOptWeight n a K := by
  ext i
  have hfeas : (n : ℝ) * 0 ≤ K := by simp [hK.le]
  have hi : optThresholdIdx n a K 0 ≤ i := by rw [optThresholdIdx_zero]; exact Fin.zero_le i
  rw [optWeight_of_le_eq_mul ha le_rfl hK hfeas hi, optThresholdIdx_zero, geomOptWeight_def]
  have hIci : (Finset.Ici (0 : Fin n)) = Finset.univ := by ext k; simp
  rw [hIci]; ring

/-! ### Average Power Constraint, Contraction Factor, and CtG Power Allocation -/

/-- Average power constraint $(\sum_{t=0}^{T-1} \sigma_t^2) / T \le \bar{\sigma}_p^2$. -/
def SatisfiesAvgPower (T : ℕ) (Pavg : ℝ) (σ : Fin T → ℝ) : Prop :=
  (∑ t : Fin T, (σ t) ^ 2) / (T : ℝ) ≤ Pavg
/-- Unfolding identity for `SatisfiesAvgPower`. -/
theorem satisfiesAvgPower_def (T : ℕ) (Pavg : ℝ) (σ : Fin T → ℝ) :
    SatisfiesAvgPower T Pavg σ = ((∑ t : Fin T, (σ t) ^ 2) / (T : ℝ) ≤ Pavg) := rfl
/-- Equivalence unfolding `SatisfiesAvgPower`. -/
@[simp, grind =] theorem satisfiesAvgPower_iff {T : ℕ} {Pavg : ℝ} {σ : Fin T → ℝ} :
    SatisfiesAvgPower T Pavg σ ↔ (∑ t : Fin T, (σ t) ^ 2) / (T : ℝ) ≤ Pavg := Iff.rfl
/-- Equivalence between `SatisfiesAvgPower` and total power budget $\le T \bar{\sigma}_p^2$. -/
theorem satisfiesAvgPower_iff_sum_sq_le {T : ℕ} [NeZero T] {Pavg : ℝ} {σ : Fin T → ℝ} :
    SatisfiesAvgPower T Pavg σ ↔ ∑ t : Fin T, (σ t) ^ 2 ≤ (T : ℝ) * Pavg := by
  rw [satisfiesAvgPower_iff, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos T)), mul_comm]

/-- Per-iteration PL contraction root $\gamma_{\mu\eta} = \sqrt{1 - \mu\eta}$. -/
noncomputable def contrFactor (μ η : ℝ) : ℝ := √(1 - μ * η)
/-- Unfolding identity for `contrFactor`. -/
theorem contrFactor_def (μ η : ℝ) : contrFactor μ η = √(1 - μ * η) := rfl
/-- At $\mu = 0$, `contrFactor` equals `1`. -/
@[simp, grind =] theorem contrFactor_zero_left (η : ℝ) : contrFactor 0 η = 1 := by
  simp [contrFactor]
/-- At $\eta = 0$, `contrFactor` equals `1`. -/
@[simp, grind =] theorem contrFactor_zero_right (μ : ℝ) : contrFactor μ 0 = 1 := by
  simp [contrFactor]
/-- Nonnegativity of `contrFactor μ η`. -/
theorem contrFactor_nonneg (μ η : ℝ) : 0 ≤ contrFactor μ η := Real.sqrt_nonneg _
/-- Strict positivity of `contrFactor μ η` when $\mu\eta < 1$. -/
theorem contrFactor_pos {μ η : ℝ} (h : μ * η < 1) : 0 < contrFactor μ η :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)
/-- Square identity $\gamma_{\mu\eta}^2 = 1 - \mu\eta$ when $\mu\eta \le 1$. -/
theorem contrFactor_sq {μ η : ℝ} (h : μ * η ≤ 1) : (contrFactor μ η) ^ 2 = 1 - μ * η :=
  Real.sq_sqrt (sub_nonneg.mpr h)
/-- Strict contraction $\gamma_{\mu\eta} < 1$ for positive $\mu > 0$ and $\eta > 0$. -/
theorem contrFactor_lt_one {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) : contrFactor μ η < 1 := by
  rw [contrFactor_def]
  by_cases hle : μ * η ≤ 1
  · exact (Real.sqrt_lt_sqrt (sub_nonneg.mpr hle) (by linarith [mul_pos hμ hη])).trans_eq
      Real.sqrt_one
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; exact zero_lt_one
/-- Concave upper bound $\sqrt{1 - \mu\eta} \le 1 - \frac{\mu\eta}{2}$ when $\mu\eta \le 1$. -/
theorem contrFactor_le_one_sub_half {μ η : ℝ} (h : μ * η ≤ 1) :
    contrFactor μ η ≤ 1 - μ * η / 2 := by
  rw [contrFactor_def, ← Real.sqrt_sq (by linarith : 0 ≤ 1 - μ * η / 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (μ * η)])
/-- Horizon-normalized geometric sum bound
$(\sum_{k=0}^{T-1} \gamma_{\mu\eta}^k)^2 / T \le 4 / (T \mu^2 \eta^2)$. -/
theorem sq_sum_contrFactor_div_le (T : ℕ) {μ η : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hμη : μ * η ≤ 1) :
    ((∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2) / (T : ℝ) ≤
      4 / ((T : ℝ) * μ ^ 2 * η ^ 2) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  let γ := contrFactor μ η
  have hγ_nn : 0 ≤ γ := contrFactor_nonneg μ η
  have hμη_pos : 0 < μ * η := mul_pos hμ hη
  have h1mγ_ge : μ * η / 2 ≤ 1 - γ := by linarith [contrFactor_le_one_sub_half hμη]
  have h1mγ_pos : 0 < 1 - γ := by linarith
  have hgeom := geom_sum_mul_neg γ T
  have hpow_nn : 0 ≤ γ ^ T := pow_nonneg hγ_nn T
  have hsum_le : ∑ k : Fin T, γ ^ (k : ℕ) ≤ 2 / (μ * η) := by
    calc ∑ k : Fin T, γ ^ (k : ℕ) = ∑ k ∈ Finset.range T, γ ^ k :=
        Fin.sum_univ_eq_sum_range (fun k ↦ γ ^ k) T
      _ ≤ 1 / (1 - γ) := by rw [le_div_iff₀ h1mγ_pos, mul_comm]; linarith
      _ ≤ 1 / (μ * η / 2) := one_div_le_one_div_of_le (half_pos hμη_pos) h1mγ_ge
      _ = 2 / (μ * η) := by field_simp
  have hsum_nn : 0 ≤ ∑ k : Fin T, γ ^ (k : ℕ) := Finset.sum_nonneg fun k _ ↦ pow_nonneg hγ_nn _
  have hsq_le : (∑ k : Fin T, γ ^ (k : ℕ)) ^ 2 ≤ 4 / (μ ^ 2 * η ^ 2) :=
    (pow_le_pow_left₀ hsum_nn hsum_le 2).trans_eq (by ring)
  exact (div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg T)).trans_eq (by rw [div_div]; ring)

/-- Purely geometric squared power schedule proportional to $\gamma_{\mu\eta}^{T - 1 - t}$. -/
noncomputable def geomPowerSq (T : ℕ) (Pavg μ η : ℝ) (t : Fin T) : ℝ :=
  ((contrFactor μ η) ^ (T - 1 - (t : ℕ)) / ∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) *
    ((T : ℝ) * Pavg)
/-- Unfolding identity for `geomPowerSq`. -/
theorem geomPowerSq_def (T : ℕ) (Pavg μ η : ℝ) (t : Fin T) :
    geomPowerSq T Pavg μ η t =
      ((contrFactor μ η) ^ (T - 1 - (t : ℕ)) / ∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) *
        ((T : ℝ) * Pavg) := rfl
/-- Purely geometric transmission amplitude schedule $\sigma_t = \sqrt{\sigma_t^2}$. -/
noncomputable def geomPower (T : ℕ) (Pavg μ η : ℝ) (t : Fin T) : ℝ := √(geomPowerSq T Pavg μ η t)
/-- Unfolding identity for `geomPower`. -/
theorem geomPower_def (T : ℕ) (Pavg μ η : ℝ) (t : Fin T) :
    geomPower T Pavg μ η t = √(geomPowerSq T Pavg μ η t) := rfl

private lemma sum_tail_pow_Ici (T : ℕ) (γ : ℝ) (t : Fin T) :
    ∑ ℓ ∈ Finset.Ici t, γ ^ (T - 1 - (ℓ : ℕ)) = ∑ k ∈ Finset.range (T - (t : ℕ)), γ ^ k := by
  refine Finset.sum_nbij' (fun ℓ ↦ T - 1 - (ℓ : ℕ))
    (fun k ↦ ⟨T - 1 - k, by have := t.isLt; omega⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ℓ hℓ; have := Fin.le_def.mp (Finset.mem_Ici.mp hℓ)
    exact Finset.mem_range.mpr (by have := ℓ.isLt; omega)
  · intro k hk; rw [Finset.mem_Ici, Fin.le_def]; change (t : ℕ) ≤ T - 1 - k
    have := Finset.mem_range.mp hk; omega
  · intro ℓ _; ext; have := ℓ.isLt; change T - 1 - (T - 1 - (ℓ : ℕ)) = (ℓ : ℕ); omega
  · intro k hk; have := Finset.mem_range.mp hk; change T - 1 - (T - 1 - k) = k; omega
private lemma sum_rev_pow_univ (T : ℕ) (γ : ℝ) :
    ∑ s : Fin T, γ ^ (T - 1 - (s : ℕ)) = ∑ k : Fin T, γ ^ (k : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ γ ^ (T - 1 - s)) T,
    Fin.sum_univ_eq_sum_range (fun k ↦ γ ^ k) T, Finset.sum_range_reflect]
private lemma sqrt_contrFactor_two_mul_pow (T : ℕ) (μ η : ℝ) (t : Fin T) :
    √((contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ)))) = (contrFactor μ η) ^ (T - 1 - (t : ℕ)) := by
  rw [mul_comm 2, pow_mul, Real.sqrt_sq (pow_nonneg (contrFactor_nonneg μ η) _)]
private lemma ctg_pow_pos (T : ℕ) {μ η : ℝ} (hγ0 : 0 < contrFactor μ η) (t : Fin T) :
    0 < (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) := pow_pos hγ0 _
private lemma ctg_budget_pos (T : ℕ) [NeZero T] {Pavg : ℝ} (hP : 0 < Pavg) :
    0 < (T : ℝ) * Pavg := mul_pos (Nat.cast_pos.mpr (NeZero.pos T)) hP
private lemma ctg_budget_feas (T : ℕ) {Pavg σ_lb : ℝ} (hfeas_P : σ_lb ^ 2 ≤ Pavg) :
    (T : ℝ) * σ_lb ^ 2 ≤ (T : ℝ) * Pavg := mul_le_mul_of_nonneg_left hfeas_P (Nat.cast_nonneg T)

/-- Identification of `geomPowerSq` with `geomOptWeight` for geometric contraction weights. -/
theorem geomPowerSq_eq_geomOptWeight (T : ℕ) (Pavg μ η : ℝ) :
    geomPowerSq T Pavg μ η =
      geomOptWeight T (fun t : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))))
        ((T : ℝ) * Pavg) := by
  ext t; rw [geomPowerSq_def, geomOptWeight_def]
  simp only [sqrt_contrFactor_two_mul_pow]; rw [sum_rev_pow_univ, mul_comm]
/-- Strict positivity of `geomPowerSq` when $\gamma_{\mu\eta} > 0$ and $\bar{\sigma}_p^2 > 0$. -/
theorem geomPowerSq_pos {T : ℕ} [NeZero T] {Pavg μ η : ℝ}
    (hγ : 0 < contrFactor μ η) (hP : 0 < Pavg) (t : Fin T) : 0 < geomPowerSq T Pavg μ η t := by
  rw [geomPowerSq_eq_geomOptWeight]
  exact geomOptWeight_pos (ctg_pow_pos T hγ) (ctg_budget_pos T hP) t
/-- Strict positivity of `geomPower` when $\gamma_{\mu\eta} > 0$ and $\bar{\sigma}_p^2 > 0$. -/
theorem geomPower_pos {T : ℕ} [NeZero T] {Pavg μ η : ℝ}
    (hγ : 0 < contrFactor μ η) (hP : 0 < Pavg) (t : Fin T) : 0 < geomPower T Pavg μ η t :=
  Real.sqrt_pos.mpr (geomPowerSq_pos hγ hP t)
/-- Average-power tightness $(\sum_t \sigma_t^2) / T = \bar{\sigma}_p^2$ of `geomPower`. -/
theorem avg_sq_geomPower {T : ℕ} [NeZero T] {Pavg μ η : ℝ}
    (hγ : 0 < contrFactor μ η) (hP : 0 ≤ Pavg) :
    (∑ t : Fin T, (geomPower T Pavg μ η t) ^ 2) / (T : ℝ) = Pavg := by
  have hsq : ∀ t : Fin T, (geomPower T Pavg μ η t) ^ 2 = geomPowerSq T Pavg μ η t := fun t ↦
    Real.sq_sqrt (mul_nonneg (div_nonneg (pow_nonneg hγ.le _)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hγ.le _)) (mul_nonneg (Nat.cast_nonneg T) hP))
  rw [Finset.sum_congr rfl fun t _ ↦ hsq t, geomPowerSq_eq_geomOptWeight,
    sum_geomOptWeight (ctg_pow_pos T hγ),
    mul_div_cancel_left₀ Pavg (Nat.cast_pos.mpr (NeZero.pos T)).ne']
/-- `geomPower` satisfies the average transmission power constraint. -/
theorem geomPower_satisfiesAvgPower {T : ℕ} [NeZero T] {Pavg μ η : ℝ}
    (hγ : 0 < contrFactor μ η) (hP : 0 ≤ Pavg) :
    SatisfiesAvgPower T Pavg (geomPower T Pavg μ η) := (avg_sq_geomPower hγ hP).le
/-- Exact weighted noise sum for `geomPower`. -/
theorem sum_div_sq_geomPower {T : ℕ} [NeZero T] {Pavg μ η : ℝ}
    (hγ : 0 < contrFactor μ η) (hP : 0 < Pavg) :
    ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / (geomPower T Pavg μ η t) ^ 2 =
      (∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2 / ((T : ℝ) * Pavg) := by
  have hsq : (fun t ↦ (geomPower T Pavg μ η t) ^ 2) = geomPowerSq T Pavg μ η :=
    funext fun t ↦ Real.sq_sqrt (geomPowerSq_pos hγ hP t).le
  change reciprocalObj T (fun t ↦ (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))))
      (fun t ↦ (geomPower T Pavg μ η t) ^ 2) = _
  rw [hsq, geomPowerSq_eq_geomOptWeight,
    reciprocalObj_geomOptWeight (ctg_pow_pos T hγ) (ctg_budget_pos T hP)]
  simp only [sqrt_contrFactor_two_mul_pow, sum_rev_pow_univ]
/-- Global optimality of `geomPower` over all positive schedules satisfying `SatisfiesAvgPower`. -/
theorem geomPower_le_sum_div_sq {T : ℕ} [NeZero T] {Pavg μ η : ℝ} {σ : Fin T → ℝ}
    (hγ : 0 < contrFactor μ η) (hσ_pos : ∀ t, 0 < σ t) (havg : SatisfiesAvgPower T Pavg σ) :
    (∑ k : Fin T, (contrFactor μ η) ^ (k : ℕ)) ^ 2 / ((T : ℝ) * Pavg) ≤
      ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / (σ t) ^ 2 := by
  have h := sq_sum_sqrt_div_le_reciprocalObj
    (a := fun t : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))))
    (w := fun t : Fin T ↦ (σ t) ^ 2) (K := (T : ℝ) * Pavg)
    (ctg_pow_pos T hγ) (fun t ↦ pow_pos (hσ_pos t) 2)
    (satisfiesAvgPower_iff_sum_sq_le.mp havg)
  simpa only [sqrt_contrFactor_two_mul_pow, sum_rev_pow_univ, reciprocalObj_def] using h

/-- Switch time index $t_{\mathrm{switch}} \in \mathrm{Fin}\,T$ of the `CtG` power allocation. -/
noncomputable def ctgSwitchIdx (T : ℕ) [NeZero T] (Pavg μ η σ_lb : ℝ) : Fin T :=
  optThresholdIdx T (fun t : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))))
    ((T : ℝ) * Pavg) (σ_lb ^ 2)
/-- Unfolding identity for `ctgSwitchIdx`. -/
theorem ctgSwitchIdx_def (T : ℕ) [NeZero T] (Pavg μ η σ_lb : ℝ) :
    ctgSwitchIdx T Pavg μ η σ_lb =
      optThresholdIdx T (fun t : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))))
        ((T : ℝ) * Pavg) (σ_lb ^ 2) := rfl
/-- At $\sigma_{\mathrm{lb}} = 0$, the `CtG` switch index is `0`. -/
@[simp, grind =] theorem ctgSwitchIdx_zero (T : ℕ) [NeZero T] (Pavg μ η : ℝ) :
    ctgSwitchIdx T Pavg μ η 0 = 0 := by simp [ctgSwitchIdx]

private lemma ctg_pow_monotone (T : ℕ) {μ η : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η ≤ 1) :
    Monotone (fun t : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ)))) := fun s t hst ↦ by
  have hs := s.isLt; have ht := t.isLt; have hst' := Fin.le_def.mp hst
  exact pow_le_pow_of_le_one hγ0.le hγ1 (by omega)
private lemma le_div_mul_iff_mul_div_le {x G B c : ℝ} (hG : 0 < G) (hB : 0 < B) :
    x ≤ (c / G) * B ↔ G * (x / B) ≤ c := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hG, ← mul_div_assoc, div_le_iff₀ hB, mul_comm G x]
private lemma ctg_threshold_cond_iff {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η < 1) (hP : 0 < Pavg)
    (hfeas_P : σ_lb ^ 2 ≤ Pavg) (t : Fin T) :
    let a : Fin T → ℝ := fun s ↦ (contrFactor μ η) ^ (2 * (T - 1 - (s : ℕ)))
    (σ_lb ^ 2 ≤ √(a t / optLambda T a ((T : ℝ) * Pavg) (σ_lb ^ 2) t)) ↔
      ((1 - (contrFactor μ η) ^ (T - (t : ℕ))) / (1 - contrFactor μ η)) *
          (σ_lb ^ 2 / ((T : ℝ) * Pavg - (t : ℝ) * σ_lb ^ 2)) ≤
        (contrFactor μ η) ^ (T - 1 - (t : ℕ)) := by
  intro a; let γ := contrFactor μ η
  have ha := ctg_pow_pos T hγ0; have hK := ctg_budget_pos T hP
  have hfeas := ctg_budget_feas T hfeas_P
  rw [sqrt_div_optLambda_eq ha (sq_nonneg σ_lb) hK hfeas t t]
  have htail : ∑ k ∈ Finset.Ici t, √(a k) = (1 - γ ^ (T - (t : ℕ))) / (1 - γ) := by
    simp only [a, sqrt_contrFactor_two_mul_pow]
    rw [sum_tail_pow_Ici, eq_div_iff (sub_pos.mpr hγ1).ne']
    linarith [geom_sum_mul_neg γ (T - (t : ℕ))]
  have hG_pos : 0 < (1 - γ ^ (T - (t : ℕ))) / (1 - γ) := htail ▸ tail_sqrt_sum_pos ha t
  have hB_pos := residual_budget_pos (sq_nonneg σ_lb) hK hfeas t
  have hsqrt_at : √(a t) = γ ^ (T - 1 - (t : ℕ)) := sqrt_contrFactor_two_mul_pow T μ η t
  rw [htail, hsqrt_at]; exact le_div_mul_iff_mul_div_le hG_pos hB_pos

/-- `ctgSwitchIdx` satisfies the geometric switch-time inequality. -/
theorem ctgSwitchIdx_spec {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η < 1) (hP : 0 < Pavg)
    (hfeas_P : σ_lb ^ 2 ≤ Pavg) :
    let tsw := ctgSwitchIdx T Pavg μ η σ_lb
    ((1 - (contrFactor μ η) ^ (T - (tsw : ℕ))) / (1 - contrFactor μ η)) *
        (σ_lb ^ 2 / ((T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2)) ≤
      (contrFactor μ η) ^ (T - 1 - (tsw : ℕ)) :=
  (ctg_threshold_cond_iff hγ0 hγ1 hP hfeas_P _).mp
    (le_sqrt_div_optLambda_optThresholdIdx (ctg_pow_pos T hγ0) (sq_nonneg σ_lb)
      (ctg_budget_pos T hP) (ctg_budget_feas T hfeas_P))
/-- Minimality bound: any `t` satisfying the switch inequality satisfies `ctgSwitchIdx ≤ t`. -/
theorem ctgSwitchIdx_le {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ} {t : Fin T}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η < 1) (hP : 0 < Pavg)
    (hfeas_P : σ_lb ^ 2 ≤ Pavg)
    (ht : ((1 - (contrFactor μ η) ^ (T - (t : ℕ))) / (1 - contrFactor μ η)) *
        (σ_lb ^ 2 / ((T : ℝ) * Pavg - (t : ℝ) * σ_lb ^ 2)) ≤
      (contrFactor μ η) ^ (T - 1 - (t : ℕ))) : ctgSwitchIdx T Pavg μ η σ_lb ≤ t :=
  optThresholdIdx_le ((ctg_threshold_cond_iff hγ0 hγ1 hP hfeas_P t).mpr ht)
/-- Every time index strictly before `ctgSwitchIdx` strictly violates the switch inequality. -/
theorem lt_of_lt_ctgSwitchIdx {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ} {t : Fin T}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η < 1) (hP : 0 < Pavg)
    (hfeas_P : σ_lb ^ 2 ≤ Pavg) (ht : t < ctgSwitchIdx T Pavg μ η σ_lb) :
    (contrFactor μ η) ^ (T - 1 - (t : ℕ)) <
      ((1 - (contrFactor μ η) ^ (T - (t : ℕ))) / (1 - contrFactor μ η)) *
        (σ_lb ^ 2 / ((T : ℝ) * Pavg - (t : ℝ) * σ_lb ^ 2)) := by
  by_contra hge; exact not_le_of_gt ht (ctgSwitchIdx_le hγ0 hγ1 hP hfeas_P (not_lt.mp hge))
/-- Exact characterization of `ctgSwitchIdx` as the minimum `t` satisfying the switch bound. -/
theorem ctgSwitchIdx_eq_iff {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η < 1) (hP : 0 < Pavg)
    (hfeas_P : σ_lb ^ 2 ≤ Pavg) (t₀ : Fin T) :
    ctgSwitchIdx T Pavg μ η σ_lb = t₀ ↔
      ((1 - (contrFactor μ η) ^ (T - (t₀ : ℕ))) / (1 - contrFactor μ η)) *
          (σ_lb ^ 2 / ((T : ℝ) * Pavg - (t₀ : ℝ) * σ_lb ^ 2)) ≤
        (contrFactor μ η) ^ (T - 1 - (t₀ : ℕ)) ∧
      ∀ t < t₀,
        (contrFactor μ η) ^ (T - 1 - (t : ℕ)) <
          ((1 - (contrFactor μ η) ^ (T - (t : ℕ))) / (1 - contrFactor μ η)) *
            (σ_lb ^ 2 / ((T : ℝ) * Pavg - (t : ℝ) * σ_lb ^ 2)) := by
  rw [ctgSwitchIdx_def, optThresholdIdx_eq_iff (ctg_pow_pos T hγ0) (sq_nonneg σ_lb)
    (ctg_budget_pos T hP) (ctg_budget_feas T hfeas_P)]
  have hiff := ctg_threshold_cond_iff (T := T) hγ0 hγ1 hP hfeas_P
  refine ⟨fun ⟨ht₀, hlt⟩ ↦ ⟨(hiff t₀).mp ht₀, fun t ht ↦ ?_⟩,
    fun ⟨ht₀, hlt⟩ ↦ ⟨(hiff t₀).mpr ht₀, fun t ht ↦ ?_⟩⟩
  · by_contra hge; exact not_le_of_gt (hlt t ht) ((hiff t).mpr (not_lt.mp hge))
  · by_contra hge; exact not_le_of_gt (hlt t ht) ((hiff t).mp (not_lt.mp hge))

/-- Constant-then-Geometric (`CtG`) squared power schedule $\sigma_t^2$. -/
noncomputable def ctgPowerSq (T : ℕ) [NeZero T] (Pavg μ η σ_lb : ℝ) (t : Fin T) : ℝ :=
  optWeight T (fun s : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (s : ℕ))))
    ((T : ℝ) * Pavg) (σ_lb ^ 2) t
/-- Unfolding identity for `ctgPowerSq`. -/
theorem ctgPowerSq_def (T : ℕ) [NeZero T] (Pavg μ η σ_lb : ℝ) (t : Fin T) :
    ctgPowerSq T Pavg μ η σ_lb t =
      optWeight T (fun s : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (s : ℕ))))
        ((T : ℝ) * Pavg) (σ_lb ^ 2) t := rfl
/-- Constant-then-Geometric (`CtG`) amplitude schedule $\sigma_t = \sqrt{\sigma_t^2}$. -/
noncomputable def ctgPower (T : ℕ) [NeZero T] (Pavg μ η σ_lb : ℝ) (t : Fin T) : ℝ :=
  √(ctgPowerSq T Pavg μ η σ_lb t)
/-- Unfolding identity for `ctgPower`. -/
theorem ctgPower_def (T : ℕ) [NeZero T] (Pavg μ η σ_lb : ℝ) (t : Fin T) :
    ctgPower T Pavg μ η σ_lb t = √(ctgPowerSq T Pavg μ η σ_lb t) := rfl
/-- Constant-phase evaluation of `ctgPowerSq` for $t < t_{\mathrm{switch}}$. -/
theorem ctgPowerSq_of_lt {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ} {t : Fin T}
    (ht : t < ctgSwitchIdx T Pavg μ η σ_lb) : ctgPowerSq T Pavg μ η σ_lb t = σ_lb ^ 2 :=
  optWeight_of_lt ht
/-- Constant-phase evaluation of `ctgPower` before `ctgSwitchIdx` for nonnegative `σ_lb`. -/
theorem ctgPower_of_lt {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ} {t : Fin T}
    (hσ : 0 ≤ σ_lb) (ht : t < ctgSwitchIdx T Pavg μ η σ_lb) :
    ctgPower T Pavg μ η σ_lb t = σ_lb := by
  rw [ctgPower_def, ctgPowerSq_of_lt ht, Real.sqrt_sq hσ]
/-- Geometric-phase evaluation of `ctgPowerSq` for $t \ge t_{\mathrm{switch}}$. -/
theorem ctgPowerSq_of_le {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ} {t : Fin T}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) (hfeas_P : σ_lb ^ 2 ≤ Pavg)
    (ht : ctgSwitchIdx T Pavg μ η σ_lb ≤ t) :
    let tsw := ctgSwitchIdx T Pavg μ η σ_lb
    ctgPowerSq T Pavg μ η σ_lb t =
      ((contrFactor μ η) ^ (T - 1 - (t : ℕ)) /
          ∑ ℓ ∈ Finset.Ici tsw, (contrFactor μ η) ^ (T - 1 - (ℓ : ℕ))) *
        ((T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2) := by
  intro tsw
  rw [ctgPowerSq_def, optWeight_of_le_eq_mul (ctg_pow_pos T hγ0) (sq_nonneg σ_lb)
    (ctg_budget_pos T hP) (ctg_budget_feas T hfeas_P) ht]
  simp only [sqrt_contrFactor_two_mul_pow, tsw, ctgSwitchIdx_def]
/-- Strict positivity of `ctgPowerSq` under positive contraction and feasible power budget. -/
theorem ctgPowerSq_pos {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) (hfeas_P : σ_lb ^ 2 ≤ Pavg) (t : Fin T) :
    0 < ctgPowerSq T Pavg μ η σ_lb t :=
  optWeight_pos (ctg_pow_pos T hγ0) (sq_nonneg σ_lb) (ctg_budget_pos T hP)
    (ctg_budget_feas T hfeas_P) t
/-- Strict positivity of `ctgPower` under positive contraction and feasible power budget. -/
theorem ctgPower_pos {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) (hfeas_P : σ_lb ^ 2 ≤ Pavg) (t : Fin T) :
    0 < ctgPower T Pavg μ η σ_lb t := Real.sqrt_pos.mpr (ctgPowerSq_pos hγ0 hP hfeas_P t)
/-- Square identity `(ctgPower T Pavg μ η σ_lb t) ^ 2 = ctgPowerSq T Pavg μ η σ_lb t`. -/
theorem sq_ctgPower {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) (hfeas_P : σ_lb ^ 2 ≤ Pavg) (t : Fin T) :
    (ctgPower T Pavg μ η σ_lb t) ^ 2 = ctgPowerSq T Pavg μ η σ_lb t :=
  Real.sq_sqrt (ctgPowerSq_pos hγ0 hP hfeas_P t).le
/-- Total squared power identity $\sum_t \sigma_t^2 = T \bar{\sigma}_p^2$ for `ctgPowerSq`. -/
theorem sum_ctgPowerSq {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) (hfeas_P : σ_lb ^ 2 ≤ Pavg) :
    ∑ t : Fin T, ctgPowerSq T Pavg μ η σ_lb t = (T : ℝ) * Pavg :=
  sum_optWeight (ctg_pow_pos T hγ0) (sq_nonneg σ_lb) (ctg_budget_pos T hP)
    (ctg_budget_feas T hfeas_P)
/-- Average-power tightness $(\sum_t \sigma_t^2) / T = \bar{\sigma}_p^2$ for `ctgPower`. -/
theorem avg_sq_ctgPower {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) (hfeas_P : σ_lb ^ 2 ≤ Pavg) :
    (∑ t : Fin T, (ctgPower T Pavg μ η σ_lb t) ^ 2) / (T : ℝ) = Pavg := by
  rw [Finset.sum_congr rfl fun t _ ↦ sq_ctgPower hγ0 hP hfeas_P t,
    sum_ctgPowerSq hγ0 hP hfeas_P,
    mul_div_cancel_left₀ Pavg (Nat.cast_pos.mpr (NeZero.pos T)).ne']
/-- `ctgPower` satisfies the average transmission power constraint. -/
theorem ctgPower_satisfiesAvgPower {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) (hfeas_P : σ_lb ^ 2 ≤ Pavg) :
    SatisfiesAvgPower T Pavg (ctgPower T Pavg μ η σ_lb) := (avg_sq_ctgPower hγ0 hP hfeas_P).le
/-- Pointwise lower bound $\sigma_{\mathrm{lb}}^2 \le \sigma_t^2$ for `ctgPowerSq`. -/
theorem sq_le_ctgPowerSq {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η ≤ 1) (hP : 0 < Pavg)
    (hfeas_P : σ_lb ^ 2 ≤ Pavg) (t : Fin T) :
    σ_lb ^ 2 ≤ ctgPowerSq T Pavg μ η σ_lb t :=
  le_optWeight (ctg_pow_pos T hγ0) (ctg_pow_monotone T hγ0 hγ1) (sq_nonneg σ_lb)
    (ctg_budget_pos T hP) (ctg_budget_feas T hfeas_P) t
/-- Pointwise lower bound $\sigma_{\mathrm{lb}} \le \sigma_t$ for `ctgPower`. -/
theorem le_ctgPower {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η ≤ 1) (hP : 0 < Pavg)
    (hfeas_P : σ_lb ^ 2 ≤ Pavg) (t : Fin T) : σ_lb ≤ ctgPower T Pavg μ η σ_lb t := by
  calc σ_lb ≤ |σ_lb| := le_abs_self σ_lb
    _ = √(σ_lb ^ 2) := (Real.sqrt_sq_eq_abs σ_lb).symm
    _ ≤ √(ctgPowerSq T Pavg μ η σ_lb t) := Real.sqrt_le_sqrt (sq_le_ctgPowerSq hγ0 hγ1 hP hfeas_P t)
/-- At $\sigma_{\mathrm{lb}} = 0$, `ctgPowerSq` reduces identically to `geomPowerSq`. -/
theorem ctgPowerSq_zero {T : ℕ} [NeZero T] {Pavg μ η : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) :
    ctgPowerSq T Pavg μ η 0 = geomPowerSq T Pavg μ η := by
  ext t; rw [ctgPowerSq_def, zero_pow two_ne_zero,
    optWeight_zero_lower (ctg_pow_pos T hγ0) (ctg_budget_pos T hP), geomPowerSq_eq_geomOptWeight]
/-- At $\sigma_{\mathrm{lb}} = 0$, `ctgPower` reduces identically to `geomPower`. -/
theorem ctgPower_zero {T : ℕ} [NeZero T] {Pavg μ η : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) :
    ctgPower T Pavg μ η 0 = geomPower T Pavg μ η := by
  ext t; rw [ctgPower_def, ctgPowerSq_zero hγ0 hP, geomPower_def]
/-- Exact weighted noise-variance sum identity for the `CtG` power schedule. -/
theorem sum_div_sq_ctgPower {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ}
    (hγ0 : 0 < contrFactor μ η) (hP : 0 < Pavg) (hfeas_P : σ_lb ^ 2 ≤ Pavg) :
    let tsw := ctgSwitchIdx T Pavg μ η σ_lb
    ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) /
        (ctgPower T Pavg μ η σ_lb t) ^ 2 =
      (∑ t ∈ Finset.Iio tsw, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ)))) / σ_lb ^ 2 +
        (∑ t ∈ Finset.Ici tsw, (contrFactor μ η) ^ (T - 1 - (t : ℕ))) ^ 2 /
          ((T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2) := by
  intro tsw; simp only [sq_ctgPower hγ0 hP hfeas_P, ctgPowerSq_def, tsw, ctgSwitchIdx_def]
  have hval := reciprocalObj_optWeight
    (a := fun t : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))))
    (K := (T : ℝ) * Pavg) (C_L := σ_lb ^ 2)
    (ctg_pow_pos T hγ0) (sq_nonneg σ_lb) (ctg_budget_pos T hP) (ctg_budget_feas T hfeas_P)
  simpa only [reciprocalObj_def, sqrt_contrFactor_two_mul_pow] using hval
/-- Optimality of `ctgPower` over schedules satisfying `SatisfiesAvgPower` and `σ_lb ≤ σ t`. -/
theorem ctgPower_le_sum_div_sq {T : ℕ} [NeZero T] {Pavg μ η σ_lb : ℝ} {σ : Fin T → ℝ}
    (hγ0 : 0 < contrFactor μ η) (hγ1 : contrFactor μ η ≤ 1)
    (hσ_lb : 0 < σ_lb) (havg : SatisfiesAvgPower T Pavg σ) (hlb : ∀ t, σ_lb ≤ σ t) :
    ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) /
        (ctgPower T Pavg μ η σ_lb t) ^ 2 ≤
      ∑ t : Fin T, (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))) / (σ t) ^ 2 := by
  have hw : IsFeasibleWeight T ((T : ℝ) * Pavg) (σ_lb ^ 2) (fun t ↦ (σ t) ^ 2) :=
    ⟨satisfiesAvgPower_iff_sum_sq_le.mp havg, fun t ↦ pow_le_pow_left₀ hσ_lb.le (hlb t) 2⟩
  have hfeas_P : σ_lb ^ 2 ≤ Pavg :=
    le_of_mul_le_mul_left hw.mul_le_budget (Nat.cast_pos.mpr (NeZero.pos T))
  have hP : 0 < Pavg := (pow_pos hσ_lb 2).trans_le hfeas_P
  simp only [sq_ctgPower hγ0 hP hfeas_P, ctgPowerSq_def]
  have hopt := optWeight_le_reciprocalObj_of_isFeasibleWeight
    (a := fun t : Fin T ↦ (contrFactor μ η) ^ (2 * (T - 1 - (t : ℕ))))
    (w := fun t ↦ (σ t) ^ 2) (K := (T : ℝ) * Pavg) (C_L := σ_lb ^ 2)
    (ctg_pow_pos T hγ0) (ctg_pow_monotone T hγ0 hγ1) (pow_pos hσ_lb 2) hw
  simpa only [reciprocalObj_def] using hopt

end Papers.arxiv_2507_15806
