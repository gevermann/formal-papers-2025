module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell Gabrys, Stefan Sremac, "A Convex
   Optimization Approach to the Discrete Hanging Chain Problem", arXiv:2510.20917,
   https://arxiv.org/abs/2510.20917v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20917.Problem
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Convex Reformulation and Equivalence of Optimal Solutions

Formalizes Section 3 of Gabrys and Sremac, *A Convex Optimization Approach
to the Discrete Hanging Chain Problem* (`arXiv:2510.20917v1`), proving that the relaxed
inequality-constrained problem is a strictly convex optimization problem whose
optimal solution set coincides with the optimal solution set of the non-convex problem and
consists of a unique configuration.

## Main declarations

- `Papers.arxiv_2510_20917.strictConvexOn_neg_sqrt_sub_sq`: strict convexity of
  `x ↦ -√(a^2 - x^2)` on `[-a, a]` for `a > 0`.
- `Papers.arxiv_2510_20917.ChainParams.objective_convexOn`,
  `Papers.arxiv_2510_20917.ChainParams.ineqConstraint_strictConvexOn`,
  `Papers.arxiv_2510_20917.ChainParams.feasibleConvSet_convex`: convexity of the objective,
  strict convexity of the inequality constraint `g(y) = d - ∑ √(ℓ_i^2 - y_i^2)`, and convexity
  of the feasible region of `\label{eq:conv}`.
- `Papers.arxiv_2510_20917.ChainParams.ineqConstraint_eq_zero_of_isOptimalConv`,
  `Papers.arxiv_2510_20917.ChainParams.isOptimalConv_iff_isOptimalMain`,
  `Papers.arxiv_2510_20917.ChainParams.optimalConvSet_eq_optimalMainSet`,
  `Papers.arxiv_2510_20917.ChainParams.existsUnique_isOptimalConv`,
  `Papers.arxiv_2510_20917.ChainParams.existsUnique_isOptimalMain`: tightness of the inequality
  constraint at optimality, equality of the optimal solution sets of `\label{eq:conv}` and
  `\label{eq:main}`, and uniqueness of the optimal configuration.

## Source correspondence

- `\label{itm:conv1}` (`24HangingChain.tex:175-176`): `objective_convexOn`,
  `ineqConstraint_strictConvexOn`, `feasibleConvSet_convex`.
- `\label{itm:conv2}` (`24HangingChain.tex:177-178`): `ineqConstraint_eq_zero_of_isOptimalConv`,
  `isOptimalConv_iff_isOptimalMain`, `optimalConvSet_eq_optimalMainSet`,
  `existsUnique_isOptimalConv`, `existsUnique_isOptimalMain`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_20917

/-! ### 1. Strict Convexity of `-√(a^2 - x^2)` on `[-a, a]` -/

private lemma sub_sq_pos_of_mem_Ioo {a x : ℝ} (hx : x ∈ Ioo (-a) a) : 0 < a ^ 2 - x ^ 2 := by
  have h1 : 0 < a + x := by linarith [hx.1]
  have h2 : 0 < a - x := by linarith [hx.2]
  have hmul : 0 < (a + x) * (a - x) := mul_pos h1 h2
  linarith

private lemma sub_sq_nonneg_of_mem_Icc {a x : ℝ} (hx : x ∈ Icc (-a) a) : 0 ≤ a ^ 2 - x ^ 2 := by
  have h1 : 0 ≤ a + x := by linarith [hx.1]
  have h2 : 0 ≤ a - x := by linarith [hx.2]
  have hmul : 0 ≤ (a + x) * (a - x) := mul_nonneg h1 h2
  linarith

private lemma hasDerivAt_neg_sqrt_sub_sq {a x : ℝ} (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (fun t : ℝ ↦ -Real.sqrt (a ^ 2 - t ^ 2)) (x / Real.sqrt (a ^ 2 - x ^ 2)) x := by
  have hpos : 0 < a ^ 2 - x ^ 2 := sub_sq_pos_of_mem_Ioo hx
  have hinner : HasDerivAt (fun t : ℝ ↦ a ^ 2 - t ^ 2) (0 - 2 * x) x :=
    (hasDerivAt_const x (a ^ 2)).sub (by simpa using hasDerivAt_pow 2 x)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 - t ^ 2))
      ((0 - 2 * x) / (2 * Real.sqrt (a ^ 2 - x ^ 2))) x :=
    hinner.sqrt hpos.ne'
  convert hsqrt.neg using 1
  field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']
  ring

private lemma hasDerivAt_div_sqrt_sub_sq {a x : ℝ} (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (a ^ 2 - t ^ 2))
      (a ^ 2 / (Real.sqrt (a ^ 2 - x ^ 2) * (a ^ 2 - x ^ 2))) x := by
  have hpos : 0 < a ^ 2 - x ^ 2 := sub_sq_pos_of_mem_Ioo hx
  have hsq_pos : 0 < Real.sqrt (a ^ 2 - x ^ 2) := Real.sqrt_pos.2 hpos
  have hinner : HasDerivAt (fun t : ℝ ↦ a ^ 2 - t ^ 2) (0 - 2 * x) x :=
    (hasDerivAt_const x (a ^ 2)).sub (by simpa using hasDerivAt_pow 2 x)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 - t ^ 2))
      ((0 - 2 * x) / (2 * Real.sqrt (a ^ 2 - x ^ 2))) x :=
    hinner.sqrt hpos.ne'
  have hval :
      (1 * Real.sqrt (a ^ 2 - x ^ 2) - x * ((0 - 2 * x) / (2 * Real.sqrt (a ^ 2 - x ^ 2)))) /
      Real.sqrt (a ^ 2 - x ^ 2) ^ 2 =
      a ^ 2 / (Real.sqrt (a ^ 2 - x ^ 2) * (a ^ 2 - x ^ 2)) := by
    field_simp [hsq_pos.ne', hpos.ne']
    rw [Real.sq_sqrt hpos.le]
    ring
  rw [← hval]
  exact (hasDerivAt_id x).div hsqrt hsq_pos.ne'

/-- For `a > 0`, the single-variable function `x ↦ -√(a^2 - x^2)` is strictly convex on `[-a, a]`
(`24HangingChain.tex:163`). -/
theorem strictConvexOn_neg_sqrt_sub_sq {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Icc (-a) a) (fun x : ℝ ↦ -Real.sqrt (a ^ 2 - x ^ 2)) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc (-a) a) ?_ ?_
  · fun_prop
  · rw [interior_Icc]
    intro x hx
    have heq : deriv (fun t : ℝ ↦ -Real.sqrt (a ^ 2 - t ^ 2)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ t / Real.sqrt (a ^ 2 - t ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (hasDerivAt_neg_sqrt_sub_sq ht).deriv
    have hderiv2 : deriv^[2] (fun t : ℝ ↦ -Real.sqrt (a ^ 2 - t ^ 2)) x =
        a ^ 2 / (Real.sqrt (a ^ 2 - x ^ 2) * (a ^ 2 - x ^ 2)) := by
      change deriv (deriv (fun t : ℝ ↦ -Real.sqrt (a ^ 2 - t ^ 2))) x = _
      rw [heq.deriv_eq, (hasDerivAt_div_sqrt_sub_sq hx).deriv]
    rw [hderiv2]
    have hpos : 0 < a ^ 2 - x ^ 2 := sub_sq_pos_of_mem_Ioo hx
    exact div_pos (sq_pos_of_pos ha) (mul_pos (Real.sqrt_pos.2 hpos) hpos)

/-! ### 2. Convexity and Compactness of the Relaxed Formulation -/

namespace ChainParams

section ConvexityAndCompactness
variable {n : ℕ}

/-- The box domain `{y | ∀ i, |y i| ≤ len i}` is convex. -/
theorem boxSet_convex (p : ChainParams n) : Convex ℝ p.boxSet := by
  intro y hy z hz a b ha hb hab
  rw [mem_boxSet_iff, inBox_iff] at hy hz ⊢
  intro i
  have h1 : a * |y i| ≤ a * p.len i := mul_le_mul_of_nonneg_left (hy i) ha
  have h2 : b * |z i| ≤ b * p.len i := mul_le_mul_of_nonneg_left (hz i) hb
  calc
    |(a • y + b • z) i| = |a * y i + b * z i| := by simp [smul_eq_mul]
    _ ≤ |a * y i| + |b * z i| := abs_add_le _ _
    _ = a * |y i| + b * |z i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * p.len i + b * p.len i := add_le_add h1 h2
    _ = p.len i := by linear_combination p.len i * hab

/-- The linear objective `f(y) = ∑ c_i y_i` is convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem objective_convexOn (p : ChainParams n) : ConvexOn ℝ univ p.objective := by
  refine ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ ?_⟩
  rw [objective_def, objective_def, objective_def]
  have hsum : (∑ i : Fin n, p.coeff i * (a • y + b • z) i) =
      a * (∑ i : Fin n, p.coeff i * y i) + b * (∑ i : Fin n, p.coeff i * z i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact hsum.le

/-- Under `IsValid`, the inequality constraint function `g(y) = d - ∑ √(ℓ_i^2 - y_i^2)` is
strictly convex on the box domain `boxSet` (`\label{itm:conv1}`, `24HangingChain.tex:160-163`). -/
theorem ineqConstraint_strictConvexOn {p : ChainParams n} (hp : p.IsValid) :
    StrictConvexOn ℝ p.boxSet p.ineqConstraint := by
  refine ⟨p.boxSet_convex, fun y hy z hz hyz a b ha hb hab ↦ ?_⟩
  rw [mem_boxSet_iff, inBox_iff] at hy hz
  have hcoord_le : ∀ i : Fin n,
      -Real.sqrt (p.len i ^ 2 - (a • y + b • z) i ^ 2) ≤
        a * (-Real.sqrt (p.len i ^ 2 - y i ^ 2)) + b * (-Real.sqrt (p.len i ^ 2 - z i ^ 2)) := by
    intro i
    have hsc := (strictConvexOn_neg_sqrt_sub_sq (hp.len_pos i)).convexOn
    have hyi : y i ∈ Icc (-p.len i) (p.len i) := abs_le.1 (hy i)
    have hzi : z i ∈ Icc (-p.len i) (p.len i) := abs_le.1 (hz i)
    have h := hsc.2 hyi hzi ha.le hb.le hab
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hdiff : ∃ i₀ : Fin n, y i₀ ≠ z i₀ := by
    by_contra hall
    push Not at hall
    exact hyz (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hdiff
  have hstrict_i₀ :
      -Real.sqrt (p.len i₀ ^ 2 - (a • y + b • z) i₀ ^ 2) <
        a * (-Real.sqrt (p.len i₀ ^ 2 - y i₀ ^ 2)) +
          b * (-Real.sqrt (p.len i₀ ^ 2 - z i₀ ^ 2)) := by
    have hsc := strictConvexOn_neg_sqrt_sub_sq (hp.len_pos i₀)
    have hyi₀ : y i₀ ∈ Icc (-p.len i₀) (p.len i₀) := abs_le.1 (hy i₀)
    have hzi₀ : z i₀ ∈ Icc (-p.len i₀) (p.len i₀) := abs_le.1 (hz i₀)
    have h := hsc.2 hyi₀ hzi₀ hi₀ ha hb hab
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hsum_lt :
      (∑ i : Fin n, -Real.sqrt (p.len i ^ 2 - (a • y + b • z) i ^ 2)) <
        ∑ i : Fin n, (a * (-Real.sqrt (p.len i ^ 2 - y i ^ 2)) +
          b * (-Real.sqrt (p.len i ^ 2 - z i ^ 2))) :=
    Finset.sum_lt_sum (fun i _ ↦ hcoord_le i) ⟨i₀, Finset.mem_univ i₀, hstrict_i₀⟩
  rw [ineqConstraint_def, ineqConstraint_def, ineqConstraint_def]
  simp only [smul_eq_mul]
  have hrhs :
      a * (p.dist - ∑ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2)) +
        b * (p.dist - ∑ i : Fin n, Real.sqrt (p.len i ^ 2 - z i ^ 2)) =
      p.dist + ∑ i : Fin n, (a * (-Real.sqrt (p.len i ^ 2 - y i ^ 2)) +
        b * (-Real.sqrt (p.len i ^ 2 - z i ^ 2))) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
    linear_combination p.dist * hab
  have hlhs :
      p.dist - ∑ i : Fin n, Real.sqrt (p.len i ^ 2 - (a • y + b • z) i ^ 2) =
      p.dist + ∑ i : Fin n, -Real.sqrt (p.len i ^ 2 - (a • y + b • z) i ^ 2) := by
    rw [Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hlhs, hrhs]
  linarith

/-- Under `IsValid`, the feasible region of `\label{eq:conv}` is convex. -/
theorem feasibleConvSet_convex {p : ChainParams n} (hp : p.IsValid) :
    Convex ℝ p.feasibleConvSet := by
  intro y hy z hz a b ha hb hab
  rw [mem_feasibleConvSet_iff, isFeasibleConv_iff] at hy hz ⊢
  refine ⟨p.boxSet_convex hy.1 hz.1 ha hb hab, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hy.2.1, hz.2.1, mul_zero, add_zero]
  · by_cases hzero : a = 0 ∨ b = 0
    · rcases hzero with rfl | rfl
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hz.2.2
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hy.2.2
    · push Not at hzero
      have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero.1)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hzero.2)
      have hconv := (p.ineqConstraint_strictConvexOn hp).convexOn
      have hle := hconv.2 hy.1 hz.1 ha_pos.le hb_pos.le hab
      have hnonpos : a * p.ineqConstraint y + b * p.ineqConstraint z ≤ 0 := by
        nlinarith [hy.2.2, hz.2.2]
      exact hle.trans hnonpos

/-- Continuity of `ChainParams.objective` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_objective (p : ChainParams n) : Continuous p.objective := by
  have heq : p.objective = fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, p.coeff i * y i :=
    funext p.objective_def
  rw [heq]
  fun_prop

/-- Continuity of `ChainParams.ineqConstraint` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_ineqConstraint (p : ChainParams n) : Continuous p.ineqConstraint := by
  have heq : p.ineqConstraint = fun y : EuclideanSpace ℝ (Fin n) ↦
      p.dist - ∑ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2) :=
    funext p.ineqConstraint_def
  rw [heq]
  fun_prop

/-- The box domain `boxSet` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem boxSet_isCompact (p : ChainParams n) : IsCompact p.boxSet := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have heq : p.boxSet = ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | |y i| ≤ p.len i} := by
      ext y
      simp only [mem_boxSet_iff, inBox_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := ∑ i : Fin n, |p.len i|)).subset fun y hy ↦ ?_
    rw [mem_boxSet_iff, inBox_iff] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, |p.len i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsq_le : ‖y‖ ^ 2 ≤ (∑ i : Fin n, |p.len i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin n, ‖y i‖ ^ 2 = ∑ i : Fin n, |y i| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, |p.len i| ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : |y i| ≤ |p.len i| := (hy i).trans (le_abs_self _)
            nlinarith [abs_nonneg (y i), abs_nonneg (p.len i)]
        _ ≤ (∑ i : Fin n, |p.len i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [norm_nonneg y]

/-- The feasible set of `\label{eq:conv}` is compact (`24HangingChain.tex:153`). -/
theorem feasibleConvSet_isCompact (p : ChainParams n) : IsCompact p.feasibleConvSet := by
  have hsub : p.feasibleConvSet = p.boxSet ∩
      {y : EuclideanSpace ℝ (Fin n) | (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y ≤ 0} := by
    ext y
    simp only [mem_feasibleConvSet_iff, isFeasibleConv_iff, Set.mem_inter_iff, mem_boxSet_iff,
      Set.mem_ofPred_eq]
  rw [hsub]
  refine p.boxSet_isCompact.inter_right ?_
  have hclosed1 : IsClosed {y : EuclideanSpace ℝ (Fin n) | (∑ i : Fin n, y i) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hclosed2 : IsClosed {y : EuclideanSpace ℝ (Fin n) | p.ineqConstraint y ≤ 0} :=
    isClosed_le p.continuous_ineqConstraint continuous_const
  exact hclosed1.inter hclosed2

/-- Under `IsValid`, the convex program `\label{eq:conv}` admits at least one global minimizer. -/
theorem exists_isOptimalConv {p : ChainParams n} (hp : p.IsValid) :
    ∃ y : EuclideanSpace ℝ (Fin n), p.IsOptimalConv y := by
  obtain ⟨y, hy, hmin⟩ := p.feasibleConvSet_isCompact.exists_isMinOn
    ⟨0, p.zero_isFeasibleConv hp⟩ p.continuous_objective.continuousOn
  exact ⟨y, hy, hmin⟩

end ConvexityAndCompactness

/-! ### 3. Equivalence of `\label{eq:conv}` and `\label{eq:main}` and Uniqueness -/

section EquivalenceAndUniqueness
variable {n : ℕ}

private lemma exists_two_strict_box_of_ineqConstraint_neg {p : ChainParams n} (hp : p.IsValid)
    {y : EuclideanSpace ℝ (Fin n)} (hbox : p.InBox y) (hneg : p.ineqConstraint y < 0) :
    ∃ α β : Fin n, α < β ∧ |y α| < p.len α ∧ |y β| < p.len β := by
  have hsum_gt : p.dist < ∑ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2) := by
    rw [ineqConstraint_def] at hneg
    linarith
  have hterm_le : ∀ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2) ≤ p.len i := by
    intro i
    have hnonneg : 0 ≤ p.len i ^ 2 - y i ^ 2 := sub_sq_nonneg_of_mem_Icc (abs_le.1 (hbox i))
    calc
      Real.sqrt (p.len i ^ 2 - y i ^ 2) ≤ Real.sqrt (p.len i ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y i)])
      _ = p.len i := Real.sqrt_sq (hp.len_pos i).le
  have hzero_of_eq : ∀ i : Fin n, ¬ (|y i| < p.len i) → Real.sqrt (p.len i ^ 2 - y i ^ 2) = 0 := by
    intro i hnot
    have heq : |y i| = p.len i := le_antisymm (hbox i) (not_lt.1 hnot)
    have hsq : y i ^ 2 = p.len i ^ 2 := by
      have : |y i| ^ 2 = p.len i ^ 2 := by rw [heq]
      simpa [sq_abs] using this
    simp [hsq]
  have hex1 : ∃ i₁ : Fin n, |y i₁| < p.len i₁ := by
    by_contra hall
    push Not at hall
    have hsum0 : (∑ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hzero_of_eq i (not_lt.2 (hall i))
    linarith [hp.dist_pos]
  obtain ⟨i₁, hi₁⟩ := hex1
  have hex2 : ∃ i₂ : Fin n, i₂ ≠ i₁ ∧ |y i₂| < p.len i₂ := by
    by_contra hall
    push Not at hall
    have hsum_eq : (∑ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2)) =
        Real.sqrt (p.len i₁ ^ 2 - y i₁ ^ 2) := by
      refine Finset.sum_eq_single i₁ ?_ (fun h ↦ absurd (Finset.mem_univ i₁) h)
      intro i _ hne
      exact hzero_of_eq i (not_lt.2 (hall i hne))
    linarith [hterm_le i₁, hp.len_lt_dist i₁]
  obtain ⟨i₂, hne, hi₂⟩ := hex2
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact ⟨i₁, i₂, hlt, hi₁, hi₂⟩
  · exact absurd rfl hne
  · exact ⟨i₂, i₁, hgt, hi₂, hi₁⟩

/-- Every global minimizer `y` of `\label{eq:conv}` satisfies the span inequality constraint with
equality `g(y) = 0` (`24HangingChain.tex:183-212`). -/
theorem ineqConstraint_eq_zero_of_isOptimalConv {p : ChainParams n} (hp : p.IsValid)
    {y : EuclideanSpace ℝ (Fin n)} (hy : p.IsOptimalConv y) :
    p.ineqConstraint y = 0 := by
  by_contra hne
  have hneg : p.ineqConstraint y < 0 := lt_of_le_of_ne hy.1.2.2 hne
  obtain ⟨α, β, hαβ, hα_lt, hβ_lt⟩ :=
    exists_two_strict_box_of_ineqConstraint_neg hp hy.1.1 hneg
  let δ : ℝ := min (p.len α - |y α|) (p.len β - |y β|)
  have hδ_pos : 0 < δ := lt_min (sub_pos.2 hα_lt) (sub_pos.2 hβ_lt)
  let dir : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ (if i = β then (1 : ℝ) else 0) - if i = α then (1 : ℝ) else 0
  have hcont_t : ContinuousAt (fun t : ℝ ↦ p.ineqConstraint (y + t • dir)) 0 :=
    (p.continuous_ineqConstraint.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
  have h0_lt : p.ineqConstraint (y + (0 : ℝ) • dir) < 0 := by simpa using hneg
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), p.ineqConstraint (y + t • dir) < 0 :=
    hcont_t.eventually ((isOpen_gt' (0 : ℝ)).mem_nhds h0_lt)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.1 hev
  let ε : ℝ := min (δ / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hr_pos)
  have hε_le_δ : ε ≤ δ := (min_le_left _ _).trans (half_le_self hδ_pos.le)
  have hε_lt_r : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  let yhat : EuclideanSpace ℝ (Fin n) := y + ε • dir
  have hdir_apply : ∀ i : Fin n, dir i = (if i = β then (1 : ℝ) else 0) -
      if i = α then (1 : ℝ) else 0 := fun _ ↦ rfl
  have hyhat_box : p.InBox yhat := by
    intro i
    have h1 : |yhat i| ≤ |y i| + ε * |dir i| := by
      have : yhat i = y i + ε * dir i := by simp [yhat, smul_eq_mul]
      rw [this]
      calc
        |y i + ε * dir i| ≤ |y i| + |ε * dir i| := abs_add_le _ _
        _ = |y i| + ε * |dir i| := by rw [abs_mul, abs_of_pos hε_pos]
    by_cases hiα : i = α
    · have hdir_α : |dir i| = 1 := by
        simp [hdir_apply, hiα, hαβ.ne]
      have hε_α : ε ≤ p.len i - |y i| := by
        rw [hiα]
        exact hε_le_δ.trans (min_le_left _ _)
      rw [hdir_α, mul_one] at h1
      linarith
    · by_cases hiβ : i = β
      · have hdir_β : |dir i| = 1 := by
          simp [hdir_apply, hiβ, hαβ.ne']
        have hε_β : ε ≤ p.len i - |y i| := by
          rw [hiβ]
          exact hε_le_δ.trans (min_le_right _ _)
        rw [hdir_β, mul_one] at h1
        linarith
      · have hdir_i : dir i = 0 := by
          simp [hdir_apply, hiα, hiβ]
        rw [hdir_i, abs_zero, mul_zero, add_zero] at h1
        exact h1.trans (hy.1.1 i)
  have hyhat_sum : (∑ i : Fin n, yhat i) = 0 := by
    have hdir_sum : (∑ i : Fin n, dir i) = 0 := by
      simp only [hdir_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, sub_self]
    simp only [yhat, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hy.1.2.1, hdir_sum, mul_zero, add_zero]
  have hyhat_ineq : p.ineqConstraint yhat < 0 := by
    apply hr_ball
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε_lt_r
  have hyhat_feas : yhat ∈ p.feasibleConvSet := ⟨hyhat_box, hyhat_sum, hyhat_ineq.le⟩
  have hobj_lt : p.objective yhat < p.objective y := by
    have hdir_obj : (∑ i : Fin n, p.coeff i * dir i) = p.coeff β - p.coeff α := by
      simp only [hdir_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiff_obj : p.objective yhat - p.objective y = ε * (p.coeff β - p.coeff α) := by
      rw [objective_def, objective_def]
      calc
        (∑ i : Fin n, p.coeff i * yhat i) - ∑ i : Fin n, p.coeff i * y i
          = ∑ i : Fin n, p.coeff i * (yhat i - y i) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ε * ∑ i : Fin n, p.coeff i * dir i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have : yhat i - y i = ε * dir i := by simp [yhat, smul_eq_mul]
              rw [this]
              ring
        _ = ε * (p.coeff β - p.coeff α) := by rw [hdir_obj]
    have hcoeff_lt : p.coeff β < p.coeff α := coeff_strictAnti hp.mass_pos hαβ
    nlinarith
  have hle : p.objective y ≤ p.objective yhat := hy.2 hyhat_feas
  linarith

/-- Every global minimizer of `\label{eq:conv}` is feasible for `\label{eq:main}`. -/
theorem IsOptimalConv.isFeasibleMain {p : ChainParams n} (hp : p.IsValid)
    {y : EuclideanSpace ℝ (Fin n)} (hy : p.IsOptimalConv y) : p.IsFeasibleMain y :=
  ⟨hy.1.1, hy.1.2.1, p.ineqConstraint_eq_zero_of_isOptimalConv hp hy⟩

/-- Equivalence of global optimality for the convex program `\label{eq:conv}` and the non-convex
equality-constrained program `\label{eq:main}`. -/
theorem isOptimalConv_iff_isOptimalMain {p : ChainParams n} (hp : p.IsValid)
    (y : EuclideanSpace ℝ (Fin n)) :
    p.IsOptimalConv y ↔ p.IsOptimalMain y := by
  constructor
  · intro hy
    refine ⟨hy.isFeasibleMain hp, fun z hz ↦ ?_⟩
    exact hy.2 hz.isFeasibleConv
  · intro hy
    obtain ⟨y₀, hy₀⟩ := p.exists_isOptimalConv hp
    have hy₀_main : y₀ ∈ p.feasibleMainSet := hy₀.isFeasibleMain hp
    refine ⟨hy.1.isFeasibleConv, fun z hz ↦ ?_⟩
    have h1 : p.objective y ≤ p.objective y₀ := hy.2 hy₀_main
    have h2 : p.objective y₀ ≤ p.objective z := hy₀.2 hz
    exact h1.trans h2

/-- Set-equality formulation of `\label{itm:conv2}` (`24HangingChain.tex:177-178`): the set of
optimal solutions to `\label{eq:conv}` coincides with the set of optimal solutions to
`\label{eq:main}`. -/
theorem optimalConvSet_eq_optimalMainSet {p : ChainParams n} (hp : p.IsValid) :
    {y : EuclideanSpace ℝ (Fin n) | p.IsOptimalConv y} =
      {y : EuclideanSpace ℝ (Fin n) | p.IsOptimalMain y} := by
  ext y
  exact p.isOptimalConv_iff_isOptimalMain hp y

/-- Under `IsValid`, the convex program `\label{eq:conv}` has a unique optimal solution. -/
theorem existsUnique_isOptimalConv {p : ChainParams n} (hp : p.IsValid) :
    ∃! y : EuclideanSpace ℝ (Fin n), p.IsOptimalConv y := by
  obtain ⟨y₁, hy₁⟩ := p.exists_isOptimalConv hp
  refine ⟨y₁, hy₁, fun y₂ hy₂ ↦ ?_⟩
  by_contra hne
  have hobj_eq : p.objective y₂ = p.objective y₁ :=
    le_antisymm (hy₂.2 hy₁.1) (hy₁.2 hy₂.1)
  let ymid : EuclideanSpace ℝ (Fin n) := ((1 / 2 : ℝ) • y₂) + ((1 / 2 : ℝ) • y₁)
  have hymid_feas : ymid ∈ p.feasibleConvSet :=
    p.feasibleConvSet_convex hp hy₂.1 hy₁.1 (by norm_num) (by norm_num) (by norm_num)
  have hymid_obj : p.objective ymid = p.objective y₁ := by
    rw [objective_def, objective_def]
    calc
      (∑ i : Fin n, p.coeff i * ymid i)
        = (1 / 2 : ℝ) * (∑ i : Fin n, p.coeff i * y₂ i) +
            (1 / 2 : ℝ) * (∑ i : Fin n, p.coeff i * y₁ i) := by
          simp only [ymid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 / 2 : ℝ) * p.objective y₂ + (1 / 2 : ℝ) * p.objective y₁ := rfl
      _ = p.objective y₁ := by rw [hobj_eq]; ring
  have hymid_opt : p.IsOptimalConv ymid := by
    refine ⟨hymid_feas, fun z hz ↦ ?_⟩
    rw [hymid_obj]
    exact hy₁.2 hz
  have hg_mid : p.ineqConstraint ymid = 0 := p.ineqConstraint_eq_zero_of_isOptimalConv hp hymid_opt
  have hg_y₂ : p.ineqConstraint y₂ = 0 := p.ineqConstraint_eq_zero_of_isOptimalConv hp hy₂
  have hg_y₁ : p.ineqConstraint y₁ = 0 := p.ineqConstraint_eq_zero_of_isOptimalConv hp hy₁
  have hsc := (p.ineqConstraint_strictConvexOn hp).2 hy₂.1.1 hy₁.1.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  change p.ineqConstraint ymid < (1 / 2 : ℝ) * p.ineqConstraint y₂ +
    (1 / 2 : ℝ) * p.ineqConstraint y₁ at hsc
  linarith

/-- Under `IsValid`, the non-convex program `\label{eq:main}` has a unique optimal solution. -/
theorem existsUnique_isOptimalMain {p : ChainParams n} (hp : p.IsValid) :
    ∃! y : EuclideanSpace ℝ (Fin n), p.IsOptimalMain y := by
  simp_rw [← p.isOptimalConv_iff_isOptimalMain hp]
  exact p.existsUnique_isOptimalConv hp

end EquivalenceAndUniqueness

end ChainParams

end Papers.arxiv_2510_20917
