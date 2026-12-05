module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities",
   arXiv:2507.02881 (v1), https://arxiv.org/abs/2507.02881v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02881.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Examples, Remark Witnesses, and Errata Counterexamples

This module formalizes the concrete examples and remark counterexamples in Babu, Negash, and
Bogale (`arXiv:2507.02881v1`), together with compiling disproof witnesses for source discrepancies
and non-vacuity witnesses for the main fixed point and invariant approximation theorems.

## Main declarations

- `Papers.arxiv_2507_02881.tangentDisksSet`, `Papers.arxiv_2507_02881.tangentDisksCenter`,
  `Papers.arxiv_2507_02881.tangentDisks_starConvex`,
  `Papers.arxiv_2507_02881.tangentDisks_not_convex`: union of two tangent unit disks in
  $\mathbb{R}^2$ is starshaped at $(1, 0)$ but not convex.
- `Papers.arxiv_2507_02881.absOnUnitBall_isQAffine`,
  `Papers.arxiv_2507_02881.absOnUnitBall_not_isAffine`: $x \mapsto |x|$ on $[-1, 1]$ is
  $0$-affine without being affine.
- `Papers.arxiv_2507_02881.example1_9Map_not_isAffineAtOn`,
  `Papers.arxiv_2507_02881.example1_9Map_not_isQAffineOn`,
  `Papers.arxiv_2507_02881.constOneUnitInterval_isAffineAtOn`,
  `Papers.arxiv_2507_02881.constOneUnitInterval_not_isQAffineOn`: analysis of the step map on
  $[0, 1]$ and a separating witness between maps affine at $1/2$ and $1/2$-affine maps.
- `Papers.arxiv_2507_02881.cqSet_example1_10`,
  `Papers.arxiv_2507_02881.example1_10_isCqCommuting`,
  `Papers.arxiv_2507_02881.example1_10_not_commute_at_three_fifths`: $C_0$-commuting pair
  $(x \mapsto \mathbf{1}_{(1/2, 1]}(x), x \mapsto x^2)$ on $[0, 1]$ failing to commute at $3/5$.
- `Papers.arxiv_2507_02881.example2_6_S_isQAffine`,
  `Papers.arxiv_2507_02881.example2_6_T_isQAffine`,
  `Papers.arxiv_2507_02881.example2_6_AS_reciprocallyContinuous`,
  `Papers.arxiv_2507_02881.example2_6_BT_reciprocallyContinuous`,
  `Papers.arxiv_2507_02881.example2_6_AS_isCqCommuting`,
  `Papers.arxiv_2507_02881.zero_mem_cqSet_example2_6_BT`,
  `Papers.arxiv_2507_02881.example2_6_BT_not_isCqCommuting`,
  `Papers.arxiv_2507_02881.example2_6_fails_gregusMaxIneq`,
  `Papers.arxiv_2507_02881.example2_6_fails_gregusQuadIneq`: positive properties and exact
  discrepancies in the piecewise-linear four-map construction on $[0, 1]$.
- `Papers.arxiv_2507_02881.cqCommuting_not_symm`: order asymmetry of $C_q$-commutativity.
- `Papers.arxiv_2507_02881.bestApproximants_interior_not_subset_frontier`: interior point
  counterexample to unconditional $P_E(u) \subseteq \partial E$.

## Source correspondence

- `Common_Fixed_Points_of_Cq-Commuting_Maps.tex`
  (`arXiv:2507.02881v1`), Section 1 (Examples 1.6a, 1.9, 1.10a; Remark 1.8), Section 2
  (Example 2.6), and Section 3 (Lemma 3.1).
-/

public section

namespace Papers.arxiv_2507_02881

open Filter Set Topology

section TwoTangentDisks

private noncomputable def diskLeftCenter : EuclideanSpace ℝ (Fin 2) :=
  !₂[(0 : ℝ), 0]

private noncomputable def diskRightCenter : EuclideanSpace ℝ (Fin 2) :=
  !₂[(2 : ℝ), 0]

/-- The point $q = (1, 0) \in \mathbb{R}^2$ serving as the star-center of the union of two
tangent closed unit disks. -/
noncomputable def tangentDisksCenter : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 : ℝ), 0]

/-- The union $E = \overline{B}((0, 0), 1) \cup \overline{B}((2, 0), 1) \subset \mathbb{R}^2$ of
two externally tangent closed unit disks. -/
noncomputable def tangentDisksSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall diskLeftCenter 1 ∪ Metric.closedBall diskRightCenter 1

private lemma norm_sq_euclid2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma mem_closedBall_euclid2_iff (c p : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro h
    have hsq : ‖p - c‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [norm_sq_euclid2] at hsq
  · intro h
    have hsq : ‖p - c‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_sq_euclid2]
      exact h
    nlinarith [norm_nonneg (p - c)]

private lemma tangentDisksCenter_mem_left :
    tangentDisksCenter ∈ Metric.closedBall diskLeftCenter 1 := by
  rw [mem_closedBall_euclid2_iff _ _ zero_le_one]
  simp [tangentDisksCenter, diskLeftCenter]

private lemma tangentDisksCenter_mem_right :
    tangentDisksCenter ∈ Metric.closedBall diskRightCenter 1 := by
  rw [mem_closedBall_euclid2_iff _ _ zero_le_one]
  simp [tangentDisksCenter, diskRightCenter]
  norm_num

/-- The star-center $q = (1, 0)$ belongs to the two-disk union $E$. -/
lemma tangentDisksCenter_mem : tangentDisksCenter ∈ tangentDisksSet :=
  Or.inl tangentDisksCenter_mem_left

/-- The union $E = \overline{B}((0, 0), 1) \cup \overline{B}((2, 0), 1)$ is starshaped with
respect to $q = (1, 0)$. -/
theorem tangentDisks_starConvex : StarConvex ℝ tangentDisksCenter tangentDisksSet := by
  intro p hp a b ha hb hab
  rcases hp with hpL | hpR
  · exact Or.inl (convex_closedBall diskLeftCenter 1 tangentDisksCenter_mem_left hpL ha hb hab)
  · exact Or.inr (convex_closedBall diskRightCenter 1 tangentDisksCenter_mem_right hpR ha hb hab)

/-- The union $E = \overline{B}((0, 0), 1) \cup \overline{B}((2, 0), 1)$ is not convex, as the
midpoint $(1, 1)$ of $(0, 1) \in E$ and $(2, 1) \in E$ lies outside $E$. -/
theorem tangentDisks_not_convex : ¬ Convex ℝ tangentDisksSet := by
  intro hconv
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let b : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 1]
  have ha : a ∈ tangentDisksSet := by
    refine Or.inl ((mem_closedBall_euclid2_iff _ _ zero_le_one).mpr ?_)
    simp [a, diskLeftCenter]
  have hb : b ∈ tangentDisksSet := by
    refine Or.inr ((mem_closedBall_euclid2_iff _ _ zero_le_one).mpr ?_)
    simp [b, diskRightCenter]
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ tangentDisksSet :=
    hconv ha hb (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with hL | hR
  · rw [mem_closedBall_euclid2_iff _ _ zero_le_one] at hL
    simp [a, b, diskLeftCenter] at hL
  · rw [mem_closedBall_euclid2_iff _ _ zero_le_one] at hR
    simp [a, b, diskRightCenter] at hR
    norm_num at hR

end TwoTangentDisks

section RemarkAndStepExamples

/-- The absolute value self-map $T(x) = |x|$ on $[-1, 1]$. -/
@[expose] def absOnUnitBall (x : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨|x.1|, by
    have hx := x.2
    rw [mem_Icc] at hx ⊢
    exact ⟨by linarith [abs_nonneg x.1], abs_le.mpr hx⟩⟩

/-- Coercion of `absOnUnitBall` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_absOnUnitBall (x : Icc (-1 : ℝ) 1) : (absOnUnitBall x : ℝ) = |x.1| :=
  rfl

/-- The map $x \mapsto |x|$ on $[-1, 1]$ is $0$-affine. -/
theorem absOnUnitBall_isQAffine :
    IsQAffineOn (Icc (-1 : ℝ) 1) ⟨0, by norm_num⟩ absOnUnitBall := by
  refine ⟨(convex_Icc (-1 : ℝ) 1).starConvex (by norm_num), fun x l hl0 _ _ ↦ ?_⟩
  simp [abs_mul, abs_of_pos hl0]

/-- The map $x \mapsto |x|$ on $[-1, 1]$ is not affine, witnessing that $q$-affineness does not
imply affineness. -/
theorem absOnUnitBall_not_isAffine : ¬ IsAffineOn (Icc (-1 : ℝ) 1) absOnUnitBall := by
  intro haff
  let x : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let y : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have hxy : (1 / 2 : ℝ) • x.1 + (1 - (1 / 2 : ℝ)) • y.1 ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc]
    norm_num [x, y]
  have heq := haff x y (1 / 2) (by norm_num) (by norm_num) hxy
  simp [x, y] at heq
  norm_num at heq

/-- The step function on $[0, 1]$ equal to $1$ on $[0, 1)$ and $0$ at $1$. -/
@[expose] noncomputable def example1_9Map (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨if x.1 < 1 then 1 else 0, by
    split_ifs <;> norm_num⟩

/-- Coercion of `example1_9Map` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_example1_9Map (x : Icc (0 : ℝ) 1) :
    (example1_9Map x : ℝ) = if x.1 < 1 then 1 else 0 :=
  rfl

/-- In Example 1.9 of `arXiv:2507.02881v1`, the step map $T(x) = \mathbf{1}_{[0, 1)}(x)$ fails to
be affine with respect to $q = 1/2$ at $x = 1, \lambda = 1/2$, where $T(3/4) = 1 \neq 1/2$. -/
theorem example1_9Map_not_isAffineAtOn :
    ¬ IsAffineAtOn (Icc (0 : ℝ) 1) ⟨1 / 2, by norm_num⟩ example1_9Map := by
  intro haff
  let x : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hxq : (1 / 2 : ℝ) • x.1 + (1 - (1 / 2 : ℝ)) • (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rw [mem_Icc]
    norm_num [x]
  have heq := haff x (1 / 2) (by norm_num) (by norm_num) hxq
  simp [x] at heq
  norm_num at heq

/-- The step function of Example 1.9 is not $1/2$-affine since $T(1/2) = 1 \neq 1/2$. -/
theorem example1_9Map_not_isQAffineOn :
    ¬ IsQAffineOn (Icc (0 : ℝ) 1) ⟨1 / 2, by norm_num⟩ example1_9Map := by
  intro hqaff
  have hfix := congrArg Subtype.val hqaff.apply_starCenter
  simp only [coe_example1_9Map] at hfix
  norm_num at hfix

/-- The constant map $x \mapsto 1$ on $[0, 1]$. -/
@[expose] def constOneUnitInterval (_ : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1, by norm_num⟩

/-- Coercion of `constOneUnitInterval` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_constOneUnitInterval (x : Icc (0 : ℝ) 1) : (constOneUnitInterval x : ℝ) = 1 :=
  rfl

/-- The constant map $x \mapsto 1$ on $[0, 1]$ is affine with respect to $q = 1/2$. -/
theorem constOneUnitInterval_isAffineAtOn :
    IsAffineAtOn (Icc (0 : ℝ) 1) ⟨1 / 2, by norm_num⟩ constOneUnitInterval := by
  intro x l _ _ _
  simp only [coe_constOneUnitInterval, smul_eq_mul, mul_one]
  ring

/-- The constant map $x \mapsto 1$ on $[0, 1]$ is not $1/2$-affine, witnessing Remark 1.8(3). -/
theorem constOneUnitInterval_not_isQAffineOn :
    ¬ IsQAffineOn (Icc (0 : ℝ) 1) ⟨1 / 2, by norm_num⟩ constOneUnitInterval := by
  intro hqaff
  have hfix := congrArg Subtype.val hqaff.apply_starCenter
  simp at hfix

end RemarkAndStepExamples

section Example1_10

/-- The star-center $q = 0$ in $[0, 1]$. -/
@[expose] def unitZeroCenter : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

/-- Star-convexity of $[0, 1]$ at $0$. -/
lemma unitZeroCenter_starConvex : StarConvex ℝ unitZeroCenter.1 (Icc (0 : ℝ) 1) :=
  (convex_Icc (0 : ℝ) 1).starConvex unitZeroCenter.2

/-- The step map $A(x) = 0$ on $[0, 1/2]$ and $A(x) = 1$ on $(1/2, 1]$. -/
@[expose] noncomputable def example1_10A (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨if x.1 ≤ 1 / 2 then 0 else 1, by
    split_ifs <;> norm_num⟩

/-- Coercion of `example1_10A` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_example1_10A (x : Icc (0 : ℝ) 1) :
    (example1_10A x : ℝ) = if x.1 ≤ 1 / 2 then 0 else 1 :=
  rfl

/-- The squaring map $T(x) = x^2$ on $[0, 1]$. -/
@[expose] def example1_10T (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨x.1 ^ 2, by
    obtain ⟨hx0, hx1⟩ := x.2
    rw [mem_Icc]
    exact ⟨sq_nonneg x.1, by nlinarith⟩⟩

/-- Coercion of `example1_10T` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_example1_10T (x : Icc (0 : ℝ) 1) : (example1_10T x : ℝ) = x.1 ^ 2 :=
  rfl

/-- Characterization of $C_0(A, T) = [0, 1/2] \cup \{1\}$ in Example 1.10a. -/
theorem cqSet_example1_10 :
    cqSet (Icc (0 : ℝ) 1) unitZeroCenter unitZeroCenter_starConvex example1_10A example1_10T =
      {x : Icc (0 : ℝ) 1 | x.1 ≤ 1 / 2 ∨ x.1 = 1} := by
  ext x
  rw [mem_cqSet_iff]
  change (∃ k, ∃ (_ : 0 ≤ k), ∃ (_ : k ≤ 1), _) ↔ x.1 ≤ 1 / 2 ∨ x.1 = 1
  constructor
  · rintro ⟨k, hk0, hk1, hEq⟩
    have hval := congrArg Subtype.val hEq
    simp only [coe_example1_10A, coe_dilatedMap, coe_example1_10T, unitZeroCenter, smul_eq_mul,
      mul_zero, add_zero] at hval
    by_cases hx : x.1 ≤ 1 / 2
    · exact Or.inl hx
    · right
      split_ifs at hval
      obtain ⟨hx0, hx1⟩ := x.2
      by_contra hx_ne
      have hx_lt : x.1 < 1 := lt_of_le_of_ne hx1 hx_ne
      have hsq_lt : x.1 ^ 2 < 1 := by nlinarith
      have hprod_le : k * x.1 ^ 2 ≤ 1 * x.1 ^ 2 :=
        mul_le_mul_of_nonneg_right hk1 (sq_nonneg x.1)
      linarith
  · rintro (hx | hx1)
    · refine ⟨0, le_rfl, zero_le_one, Subtype.ext ?_⟩
      simp only [coe_example1_10A, coe_dilatedMap, coe_example1_10T, unitZeroCenter, smul_eq_mul,
        zero_mul]
      split_ifs; linarith
    · refine ⟨1, zero_le_one, le_rfl, Subtype.ext ?_⟩
      simp [hx1, unitZeroCenter]
      norm_num

/-- The pair $(A, T)$ in Example 1.10a is $C_0$-commuting on $[0, 1]$. -/
theorem example1_10_isCqCommuting :
    IsCqCommutingOn (Icc (0 : ℝ) 1) unitZeroCenter unitZeroCenter_starConvex
      example1_10A example1_10T := by
  intro x hx
  rw [cqSet_example1_10] at hx
  change x.1 ≤ 1 / 2 ∨ x.1 = 1 at hx
  rcases hx with hx_le | hx_eq
  · apply Subtype.ext
    obtain ⟨hx0, _⟩ := x.2
    have hsq : x.1 ^ 2 ≤ 1 / 2 := by nlinarith
    have h1 : (example1_10A (example1_10T x) : ℝ) = 0 :=
      ite_eq_left hsq
    have h2 : (example1_10A x : ℝ) = 0 :=
      ite_eq_left hx_le
    rw [h1, coe_example1_10T, h2]
    norm_num
  · apply Subtype.ext
    simp [hx_eq]

/-- At $x = 3/5 \notin C_0(A, T)$, $A(T(3/5)) = 0 \neq 1 = T(A(3/5))$. -/
theorem example1_10_not_commute_at_three_fifths :
    let x : Icc (0 : ℝ) 1 := ⟨3 / 5, by norm_num⟩
    example1_10A (example1_10T x) ≠ example1_10T (example1_10A x) := by
  intro x hEq
  have hval := congrArg Subtype.val hEq
  simp [x] at hval
  norm_num at hval

end Example1_10

section Example2_6

/-- The star-center $q = 2/3$ in $[0, 1]$. -/
@[expose] noncomputable def qTwoThirds : Icc (0 : ℝ) 1 := ⟨2 / 3, by norm_num⟩

/-- Star-convexity of $[0, 1]$ at $2/3$. -/
lemma qTwoThirds_starConvex : StarConvex ℝ qTwoThirds.1 (Icc (0 : ℝ) 1) :=
  (convex_Icc (0 : ℝ) 1).starConvex qTwoThirds.2

/-- The mapping $A$ (also equal to $B$) in Example 2.6 on $[0, 1]$. -/
@[expose] noncomputable def example2_6A (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨if x.1 < 2 / 3 then 2 / 3 else 4 / 3 - x.1, by
    obtain ⟨hx0, hx1⟩ := x.2
    rw [mem_Icc]
    split_ifs <;> constructor <;> linarith⟩

/-- Coercion of `example2_6A` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_example2_6A (x : Icc (0 : ℝ) 1) :
    (example2_6A x : ℝ) = if x.1 < 2 / 3 then 2 / 3 else 4 / 3 - x.1 :=
  rfl

/-- The mapping $B$ in Example 2.6 on $[0, 1]$ (coinciding with $A$). -/
@[expose] noncomputable def example2_6B (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  example2_6A x

/-- Coercion of `example2_6B` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_example2_6B (x : Icc (0 : ℝ) 1) :
    (example2_6B x : ℝ) = if x.1 < 2 / 3 then 2 / 3 else 4 / 3 - x.1 :=
  rfl

/-- The mapping $S$ in Example 2.6 on $[0, 1]$. -/
@[expose] noncomputable def example2_6S (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨if x.1 < 2 / 3 then 2 / 3 else 1 - x.1 / 2, by
    obtain ⟨hx0, hx1⟩ := x.2
    rw [mem_Icc]
    split_ifs <;> constructor <;> linarith⟩

/-- Coercion of `example2_6S` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_example2_6S (x : Icc (0 : ℝ) 1) :
    (example2_6S x : ℝ) = if x.1 < 2 / 3 then 2 / 3 else 1 - x.1 / 2 :=
  rfl

/-- The mapping $T$ in Example 2.6 on $[0, 1]$. -/
@[expose] noncomputable def example2_6T (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨if x.1 < 2 / 3 then 1 - x.1 / 2 else 2 / 3, by
    obtain ⟨hx0, hx1⟩ := x.2
    rw [mem_Icc]
    split_ifs <;> constructor <;> linarith⟩

/-- Coercion of `example2_6T` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_example2_6T (x : Icc (0 : ℝ) 1) :
    (example2_6T x : ℝ) = if x.1 < 2 / 3 then 1 - x.1 / 2 else 2 / 3 :=
  rfl

/-- In Example 2.6, $S$ is $(2/3)$-affine on $[0, 1]$. -/
theorem example2_6_S_isQAffine :
    IsQAffineOn (Icc (0 : ℝ) 1) qTwoThirds example2_6S := by
  refine ⟨qTwoThirds_starConvex, fun x l hl0 _ _ ↦ ?_⟩
  simp only [coe_example2_6S, qTwoThirds, smul_eq_mul]
  by_cases hx : x.1 < 2 / 3
  · have hlt : l * x.1 + (1 - l) * (2 / 3) < 2 / 3 := by nlinarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    ring
  · have hge : ¬ (l * x.1 + (1 - l) * (2 / 3) < 2 / 3) := by nlinarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    ring

/-- In Example 2.6, $T$ is $(2/3)$-affine on $[0, 1]$. -/
theorem example2_6_T_isQAffine :
    IsQAffineOn (Icc (0 : ℝ) 1) qTwoThirds example2_6T := by
  refine ⟨qTwoThirds_starConvex, fun x l hl0 _ _ ↦ ?_⟩
  simp only [coe_example2_6T, qTwoThirds, smul_eq_mul]
  by_cases hx : x.1 < 2 / 3
  · have hlt : l * x.1 + (1 - l) * (2 / 3) < 2 / 3 := by nlinarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    ring
  · have hge : ¬ (l * x.1 + (1 - l) * (2 / 3) < 2 / 3) := by nlinarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    ring

private lemma continuous_example2_6A : Continuous example2_6A := by
  rw [continuous_induced_rng]
  have h1 : Continuous (fun x : Icc (0 : ℝ) 1 ↦ min (2 / 3 : ℝ) (4 / 3 - x.1)) :=
    continuous_const.min (continuous_const.sub continuous_subtype_val)
  refine h1.congr fun x ↦ ?_
  simp only [Function.comp_apply, coe_example2_6A]
  by_cases hx : x.1 < 2 / 3
  · rw [ite_eq_left hx, min_eq_left (by linarith)]
  · rw [ite_eq_right hx, min_eq_right (by linarith)]

private lemma continuous_example2_6S : Continuous example2_6S := by
  rw [continuous_induced_rng]
  have h1 : Continuous (fun x : Icc (0 : ℝ) 1 ↦ min (2 / 3 : ℝ) (1 - x.1 / 2)) :=
    continuous_const.min (continuous_const.sub (continuous_subtype_val.div_const 2))
  refine h1.congr fun x ↦ ?_
  simp only [Function.comp_apply, coe_example2_6S]
  by_cases hx : x.1 < 2 / 3
  · rw [ite_eq_left hx, min_eq_left (by linarith)]
  · rw [ite_eq_right hx, min_eq_right (by linarith)]

private lemma continuous_example2_6T : Continuous example2_6T := by
  rw [continuous_induced_rng]
  have h1 : Continuous (fun x : Icc (0 : ℝ) 1 ↦ max (2 / 3 : ℝ) (1 - x.1 / 2)) :=
    continuous_const.max (continuous_const.sub (continuous_subtype_val.div_const 2))
  refine h1.congr fun x ↦ ?_
  simp only [Function.comp_apply, coe_example2_6T]
  by_cases hx : x.1 < 2 / 3
  · rw [ite_eq_left hx, max_eq_right (by linarith)]
  · rw [ite_eq_right hx, max_eq_left (by linarith)]

/-- In Example 2.6, $(A, S)$ is reciprocally continuous on $[0, 1]$. -/
theorem example2_6_AS_reciprocallyContinuous :
    ReciprocallyContinuousOn (Icc (0 : ℝ) 1) example2_6A example2_6S :=
  Continuous.reciprocallyContinuousOn continuous_example2_6A continuous_example2_6S

/-- In Example 2.6, $(B, T)$ is reciprocally continuous on $[0, 1]$. -/
theorem example2_6_BT_reciprocallyContinuous :
    ReciprocallyContinuousOn (Icc (0 : ℝ) 1) example2_6B example2_6T :=
  Continuous.reciprocallyContinuousOn continuous_example2_6A continuous_example2_6T

/-- In Example 2.6, $A$ and $S$ commute globally on $[0, 1]$. -/
theorem example2_6_AS_commute : Function.Commute example2_6A example2_6S := by
  intro x
  apply Subtype.ext
  simp only [coe_example2_6A, coe_example2_6S]
  split_ifs <;> linarith

/-- In Example 2.6, both $(A, S)$ and $(S, A)$ are $C_{2/3}$-commuting on $[0, 1]$. -/
theorem example2_6_AS_isCqCommuting :
    IsCqCommutingOn (Icc (0 : ℝ) 1) qTwoThirds qTwoThirds_starConvex example2_6A example2_6S ∧
      IsCqCommutingOn (Icc (0 : ℝ) 1) qTwoThirds qTwoThirds_starConvex example2_6S example2_6A :=
  ⟨Commute.isCqCommutingOn qTwoThirds_starConvex example2_6_AS_commute,
    Commute.isCqCommutingOn qTwoThirds_starConvex example2_6_AS_commute.symm⟩

/-- The star-center $q = 2/3$ is a common fixed point of $A, B, S, T$ in Example 2.6. -/
theorem example2_6_commonFixedPt :
    example2_6A qTwoThirds = qTwoThirds ∧
      example2_6B qTwoThirds = qTwoThirds ∧
      example2_6S qTwoThirds = qTwoThirds ∧
      example2_6T qTwoThirds = qTwoThirds := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    · simp only [coe_example2_6A, coe_example2_6B, coe_example2_6S, coe_example2_6T, qTwoThirds]
      norm_num

/-- Discrepancy 1 in Example 2.6: taking $k = 0 \in [0, 1]$ gives $B(0) = 2/3 = T_0(0)$, so
$0 \in C_{2/3}(B, T)$ even though Example 2.6 states $C_q(B, T) = \{2/3\}$. -/
theorem zero_mem_cqSet_example2_6_BT :
    (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
      cqSet (Icc (0 : ℝ) 1) qTwoThirds qTwoThirds_starConvex example2_6B example2_6T := by
  rw [mem_cqSet_iff]
  refine ⟨0, le_rfl, zero_le_one, Subtype.ext ?_⟩
  simp only [coe_example2_6B, coe_dilatedMap, qTwoThirds, smul_eq_mul, zero_mul, zero_add]
  norm_num

/-- Because $0 \in C_{2/3}(B, T)$ and $B(T(0)) = 1/3 \neq 2/3 = T(B(0))$, the pair $(B, T)$ in
Example 2.6 is not $C_{2/3}$-commuting when $k = 0$ is included in $C_q(B, T)$. -/
theorem example2_6_BT_not_isCqCommuting :
    ¬ IsCqCommutingOn (Icc (0 : ℝ) 1) qTwoThirds qTwoThirds_starConvex example2_6B example2_6T := by
  intro hcomm
  have heq := congrArg Subtype.val (hcomm ⟨0, by norm_num⟩ zero_mem_cqSet_example2_6_BT)
  simp only [coe_example2_6B, coe_example2_6T] at heq
  norm_num at heq

/-- For strictly positive parameters $k \in (0, 1]$, the coincidence set $C(B, T_k)$ in
Example 2.6 does equal $\{2/3\}$. -/
theorem example2_6_BT_coincidence_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (x : Icc (0 : ℝ) 1) :
    example2_6B x = dilatedMap (Icc (0 : ℝ) 1) qTwoThirds qTwoThirds_starConvex
      example2_6T k hk0.le hk1 x ↔ x = qTwoThirds := by
  constructor
  · intro hEq
    have hval := congrArg Subtype.val hEq
    simp only [coe_example2_6B, coe_dilatedMap, coe_example2_6T, qTwoThirds, smul_eq_mul] at hval
    apply Subtype.ext
    change x.1 = 2 / 3
    by_cases hx : x.1 < 2 / 3
    · rw [ite_eq_left hx, ite_eq_left hx] at hval
      nlinarith
    · rw [ite_eq_right hx, ite_eq_right hx] at hval
      linarith
  · rintro rfl
    apply Subtype.ext
    simp only [coe_example2_6B, coe_dilatedMap, coe_example2_6T, qTwoThirds, smul_eq_mul]
    split_ifs <;> linarith

/-- Discrepancy 2 in Example 2.6: at $(x, y) = (1, 1/2)$, the max-distance inequality fails because
$\|A(1) - B(1/2)\| = 1/3 > 1/4 = \max\{\delta(S(1), [q, A(1)]), \delta(T(1/2), [q, B(1/2)]),
\|S(1) - T(1/2)\|\}$. -/
theorem example2_6_fails_gregusMaxIneq :
    let x : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    let y : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    ¬ (‖(example2_6A x).1 - (example2_6B y).1‖ ≤
        max (max (Metric.infDist (example2_6S x).1 (segment ℝ qTwoThirds.1 (example2_6A x).1))
              (Metric.infDist (example2_6T y).1 (segment ℝ qTwoThirds.1 (example2_6B y).1)))
            ‖(example2_6S x).1 - (example2_6T y).1‖) := by
  intro x y hle
  have hAx : (example2_6A x).1 = 1 / 3 := by
    simp only [coe_example2_6A, x]
    norm_num
  have hBy : (example2_6B y).1 = 2 / 3 := by
    simp only [coe_example2_6B, y]
    norm_num
  have hSx : (example2_6S x).1 = 1 / 2 := by
    simp only [coe_example2_6S, x]
    norm_num
  have hTy : (example2_6T y).1 = 3 / 4 := by
    simp only [coe_example2_6T, y]
    norm_num
  have hS_mem : (example2_6S x).1 ∈ segment ℝ qTwoThirds.1 (example2_6A x).1 := by
    rw [hAx, hSx]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [qTwoThirds, smul_eq_mul]
    norm_num
  have hdS : Metric.infDist (example2_6S x).1 (segment ℝ qTwoThirds.1 (example2_6A x).1) = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    have hle0 := Metric.infDist_le_dist_of_mem (x := (example2_6S x).1) hS_mem
    rwa [dist_self] at hle0
  have hsegB : segment ℝ qTwoThirds.1 (example2_6B y).1 = {2 / 3} := by
    rw [hBy]
    have hq : qTwoThirds.1 = 2 / 3 := rfl
    rw [hq, segment_same]
  have hdT :
      Metric.infDist (example2_6T y).1 (segment ℝ qTwoThirds.1 (example2_6B y).1) = 1 / 12 := by
    rw [hsegB, Metric.infDist_singleton, hTy, Real.dist_eq]
    norm_num
  have hnormAB : ‖(example2_6A x).1 - (example2_6B y).1‖ = 1 / 3 := by
    rw [hAx, hBy, Real.norm_eq_abs]
    norm_num
  have hnormST : ‖(example2_6S x).1 - (example2_6T y).1‖ = 1 / 4 := by
    rw [hSx, hTy, Real.norm_eq_abs]
    norm_num
  rw [hnormAB, hdS, hdT, hnormST] at hle
  norm_num at hle

/-- Discrepancy 2 in Example 2.6 (quadratic form): at $(x, y) = (1, 1/2)$ with
$(c_1, c_2, c_3) = (1, 0, 0)$, the generalized Gregús-type quadratic inequality fails because
$1/9 > 1/16$. -/
theorem example2_6_fails_gregusQuadIneq :
    ¬ SatisfiesGregusQuadIneq (Icc (0 : ℝ) 1) qTwoThirds
      example2_6A example2_6B example2_6S example2_6T 1 0 0 := by
  intro ⟨_, _, _, _, _, hineq⟩
  let x : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let y : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hxy := hineq x y
  have hAx : (example2_6A x).1 = 1 / 3 := by
    simp only [coe_example2_6A, x]
    norm_num
  have hBy : (example2_6B y).1 = 2 / 3 := by
    simp only [coe_example2_6B, y]
    norm_num
  have hSx : (example2_6S x).1 = 1 / 2 := by
    simp only [coe_example2_6S, x]
    norm_num
  have hTy : (example2_6T y).1 = 3 / 4 := by
    simp only [coe_example2_6T, y]
    norm_num
  have hS_mem : (example2_6S x).1 ∈ segment ℝ qTwoThirds.1 (example2_6A x).1 := by
    rw [hAx, hSx]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [qTwoThirds, smul_eq_mul]
    norm_num
  have hdS : Metric.infDist (example2_6S x).1 (segment ℝ qTwoThirds.1 (example2_6A x).1) = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    have hle0 := Metric.infDist_le_dist_of_mem (x := (example2_6S x).1) hS_mem
    rwa [dist_self] at hle0
  have hsegB : segment ℝ qTwoThirds.1 (example2_6B y).1 = {2 / 3} := by
    rw [hBy]
    have hq : qTwoThirds.1 = 2 / 3 := rfl
    rw [hq, segment_same]
  have hdT :
      Metric.infDist (example2_6T y).1 (segment ℝ qTwoThirds.1 (example2_6B y).1) = 1 / 12 := by
    rw [hsegB, Metric.infDist_singleton, hTy, Real.dist_eq]
    norm_num
  have hnormAB : ‖(example2_6A x).1 - (example2_6B y).1‖ = 1 / 3 := by
    rw [hAx, hBy, Real.norm_eq_abs]
    norm_num
  have hnormST : ‖(example2_6S x).1 - (example2_6T y).1‖ = 1 / 4 := by
    rw [hSx, hTy, Real.norm_eq_abs]
    norm_num
  rw [hnormAB, hdS, hdT, hnormST] at hxy
  norm_num at hxy

end Example2_6

section ErrataAndNonVacuity

private def asymmMapA (_ : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1, by norm_num⟩

private def asymmMapS (_ : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨0, by norm_num⟩

/-- Order asymmetry of $C_q$-commutativity: on $E = [0, 1]$ with $q = 0$, the pair $(A, S)$ with
$A \equiv 1$ and $S \equiv 0$ is vacuously $C_0$-commuting ($C_0(A, S) = \emptyset$), whereas
$(S, A)$ is not $C_0$-commuting (since $0 \in C_0(S, A)$ via $k = 0$ and $S(A(0)) = 0 \neq 1 =
A(S(0))$). -/
theorem cqCommuting_not_symm :
    ∃ (E : Set ℝ) (q : E) (hq : StarConvex ℝ q.1 E) (A S : E → E),
      IsCqCommutingOn E q hq A S ∧ ¬ IsCqCommutingOn E q hq S A := by
  refine ⟨Icc (0 : ℝ) 1, unitZeroCenter, unitZeroCenter_starConvex, asymmMapA, asymmMapS, ?_, ?_⟩
  · intro x hx
    rw [mem_cqSet_iff] at hx
    rcases hx with ⟨k, hk0, hk1, hEq⟩
    have hval := congrArg Subtype.val hEq
    simp only [asymmMapA, asymmMapS, coe_dilatedMap, unitZeroCenter, smul_eq_mul, mul_zero,
      add_zero] at hval
    norm_num at hval
  · intro hSA
    have hmem : unitZeroCenter ∈
        cqSet (Icc (0 : ℝ) 1) unitZeroCenter unitZeroCenter_starConvex asymmMapS asymmMapA := by
      rw [mem_cqSet_iff]
      refine ⟨0, le_rfl, zero_le_one, Subtype.ext ?_⟩
      simp [asymmMapS, unitZeroCenter]
    have heq := congrArg Subtype.val (hSA unitZeroCenter hmem)
    simp [asymmMapA, asymmMapS] at heq

/-- Interior point counterexample to Lemma 3.1: for $E = [-1, 1] \subset \mathbb{R}$ and
$u = 0 \in \mathrm{int}(E)$, we have $0 \in P_E(0)$ while $0 \notin \partial E$. -/
theorem bestApproximants_interior_not_subset_frontier :
    let E : Set ℝ := Icc (-1 : ℝ) 1
    let u : ℝ := 0
    u ∈ interior E ∧ u ∈ bestApproximants E u ∧ ¬ (bestApproximants E u ⊆ frontier E) := by
  intro E u
  have hu_int : u ∈ interior E := by
    dsimp [E, u]
    rw [interior_Icc, mem_Ioo]
    norm_num
  have hu_mem : u ∈ E := interior_subset hu_int
  have hu_best : u ∈ bestApproximants E u := by
    refine mem_bestApproximants_iff.mpr ⟨hu_mem, le_antisymm ?_ ?_⟩
    · simpa using Metric.infDist_nonneg
    · simpa using Metric.infDist_le_dist_of_mem (x := u) hu_mem
  refine ⟨hu_int, hu_best, fun hsub ↦ ?_⟩
  exact (hsub hu_best).2 hu_int

end ErrataAndNonVacuity

end Papers.arxiv_2507_02881
