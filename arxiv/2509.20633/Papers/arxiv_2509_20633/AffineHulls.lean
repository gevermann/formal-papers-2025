module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Affine Hulls and
   Simplices: a Constructive Analysis", arXiv:2509.20633v1, https://arxiv.org/abs/2509.20633v1.
   Original paper copyright (c) 2025 Douglas S. Bridges, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Hulls and Linear/Affine Independence (Sections 1 and 2, part 1)

Formalization under standard Lean axioms of Section 1 and the first part of Section 2 of
Douglas S. Bridges, "Affine Hulls and Simplices: a Constructive Analysis" (`arXiv:2509.20633v1`).

## Main declarations

- Section 1: `stdBasis`, `l1Norm`, `l2Norm`, norm equivalence inequalities on `Fin n → ℝ`, and
  `IsLinearIndependentFamily` together with its equivalence to `LinearIndependent ℝ`.
- Section 2 (part 1): `IsAffineCombination`, `IsConvexCombination`, `affHull`, `convHull` (with
  `@[simp]` identifications with `affineSpan ℝ` and `convexHull ℝ`), `IsAffinelyIndependent` (with
  `@[simp]` identification with `AffineIndependent ℝ`), `sum_sub_sum_eq_sum_sub_last`,
  `sum_smul_ne_of_ne_of_sum_eq_one`, `existsUnique_barycentricCoords_of_mem_affHull`,
  `sum_smul_ne_vertex_of_coord_ne_one`, `exists_delta_l1Norm_and_norm_sub`, and
  `coord_lt_one_of_mem_stdSimplex_ne_vertex`.

## Source correspondence

- Section 1 (`Introduction`):
  - Lines 119–127: `IsLinearIndependentFamily`,
    `IsLinearIndependentFamily.eq_zero_of_sum_smul_eq_zero`,
    `isLinearIndependentFamily_iff_linearIndependent`.
  - Lines 137–148: `stdBasis`, `l1Norm`, `l2Norm`, `l2Norm_le_l1Norm`,
    `l1Norm_le_sqrt_mul_l2Norm`, `norm_le_l1Norm`, `l1Norm_le_card_mul_norm`.
- Section 2 (`Affine hulls and simplices`, lines 157–506):
  - Lines 157–166: `IsAffineCombination`, `IsConvexCombination`, `affHull`, `convHull`,
    `affHull_eq_affineSpan`, `convHull_eq_convexHull`.
  - Proposition 1: `isAffineCombination_pair_of_isAffineCombination`,
    `isAffineCombination_of_isAffineCombination`, `affHull_affHull`.
  - Proposition 2: `affHull_convHull`.
  - Lines 230–234: `IsAffinelyIndependent`, `isAffinelyIndependent_iff_affineIndependent`,
    `isAffinelyIndependent_iff_linearIndependent_sub`.
  - Lemma 3: `sum_sub_sum_eq_sum_sub_last`.
  - Proposition 4: `sum_smul_ne_of_ne_of_sum_eq_one`.
  - Corollary 5: `existsUnique_barycentricCoords_of_mem_affHull`.
  - Corollary 6: `sum_smul_ne_vertex_of_coord_ne_one`.
  - Lemma 7: `exists_delta_l1Norm_and_norm_sub`.
  - Corollary 8: `coord_lt_one_of_mem_stdSimplex_ne_vertex`.
-/

@[expose] public section

noncomputable section

open Finset Function Set

namespace Papers.arxiv_2509_20633

/-! ### Section 1: Constructive linear independence and standard norms on `ℝ^n` -/

section Section1

/-- For any $n : \mathbb{N}$ and $k : \mathrm{Fin}\,n$, the $k$-th standard basis vector in
`Fin n → ℝ`, equal to $1$ at coordinate $k$ and $0$ elsewhere. -/
def stdBasis (n : ℕ) (k : Fin n) : Fin n → ℝ := Pi.single k 1

/-- Definitional unfolding of `stdBasis`. -/
theorem stdBasis_def (n : ℕ) (k : Fin n) : stdBasis n k = Pi.single k 1 := rfl

@[simp, grind =] theorem stdBasis_apply_self (n : ℕ) (k : Fin n) : stdBasis n k k = 1 := by
  simp [stdBasis]

@[simp, grind =] theorem stdBasis_apply_ne {n : ℕ} {k j : Fin n} (h : j ≠ k) :
    stdBasis n k j = 0 := by simp [stdBasis, h]

/-- Coordinate evaluation of `stdBasis n k` at index $j$ for any $n : \mathbb{N}$. -/
theorem stdBasis_apply {n : ℕ} (k j : Fin n) : stdBasis n k j = if j = k then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

/-- Expansion of any tuple $x : \mathrm{Fin}\,n \to \mathbb{R}$ ($n : \mathbb{N}$) in the
standard basis. -/
theorem repr_stdBasis {n : ℕ} (x : Fin n → ℝ) : ∑ k : Fin n, x k • stdBasis n k = x := by
  ext j; simp [stdBasis_apply]

/-- For any $n : \mathbb{N}$, the standard basis family `stdBasis n` is linearly independent
over $\mathbb{R}$. -/
theorem linearIndependent_stdBasis (n : ℕ) : LinearIndependent ℝ (stdBasis n) := by
  rw [Fintype.linearIndependent_iff]
  exact fun c hc i ↦ by simpa [stdBasis_apply] using congrFun hc i

/-- For any $n : \mathbb{N}$, the $\ell^1$ norm $\|x\|_1 = \sum_{k : \mathrm{Fin}\,n} |x_k|$
on `Fin n → ℝ`. -/
def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ k : Fin n, |x k|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (x : Fin n → ℝ) : l1Norm x = ∑ k : Fin n, |x k| := rfl

/-- For any $n : \mathbb{N}$, the Euclidean ($\ell^2$) norm
$\|x\|_2 = \sqrt{\sum_{k : \mathrm{Fin}\,n} x_k^2}$ on `Fin n → ℝ`. -/
def l2Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ k : Fin n, x k ^ 2)

/-- Definitional unfolding of `l2Norm`. -/
theorem l2Norm_def {n : ℕ} (x : Fin n → ℝ) : l2Norm x = Real.sqrt (∑ k : Fin n, x k ^ 2) := rfl

@[simp] theorem l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] theorem l2Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l2Norm x := Real.sqrt_nonneg _

@[simp] theorem l1Norm_zero (n : ℕ) : l1Norm (0 : Fin n → ℝ) = 0 := by simp [l1Norm]

@[simp] theorem l2Norm_zero (n : ℕ) : l2Norm (0 : Fin n → ℝ) = 0 := by simp [l2Norm]

@[simp] theorem l1Norm_eq_zero {n : ℕ} {x : Fin n → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (x k)]; simp [funext_iff]

@[simp] theorem l2Norm_eq_zero {n : ℕ} {x : Fin n → ℝ} : l2Norm x = 0 ↔ x = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (x k)]; simp [funext_iff]

/-- Absolute homogeneity of `l1Norm` on `Fin n → ℝ` for any $n : \mathbb{N}$. -/
theorem l1Norm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

/-- Absolute homogeneity of `l2Norm` on `Fin n → ℝ` for any $n : \mathbb{N}$. -/
theorem l2Norm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : l2Norm (c • x) = |c| * l2Norm x := by
  simp only [l2Norm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `l1Norm` on `Fin n → ℝ` for any $n : \mathbb{N}$. -/
theorem l1Norm_add_le {n : ℕ} (x y : Fin n → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_add_le _ _

/-- Identification of `l2Norm x` with the Mathlib Euclidean norm `‖WithLp.toLp 2 x‖` on
`Fin n → ℝ` for any $n : \mathbb{N}$. -/
theorem l2Norm_eq_euclideanNorm {n : ℕ} (x : Fin n → ℝ) : l2Norm x = ‖WithLp.toLp 2 x‖ := by
  rw [l2Norm, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Triangle inequality for `l2Norm` on `Fin n → ℝ` for any $n : \mathbb{N}$. -/
theorem l2Norm_add_le {n : ℕ} (x y : Fin n → ℝ) : l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  rw [l2Norm_eq_euclideanNorm, l2Norm_eq_euclideanNorm, l2Norm_eq_euclideanNorm, WithLp.toLp_add]
  exact norm_add_le _ _

/-- For any $n : \mathbb{N}$ and $x : \mathrm{Fin}\,n \to \mathbb{R}$, $\|x\|_2 \le \|x\|_1$. -/
theorem l2Norm_le_l1Norm {n : ℕ} (x : Fin n → ℝ) : l2Norm x ≤ l1Norm x := by
  rw [l2Norm, Real.sqrt_le_iff]; refine ⟨l1Norm_nonneg x, ?_⟩
  rw [l1Norm, show ∑ k : Fin n, x k ^ 2 = ∑ k : Fin n, |x k| ^ 2 from
    Finset.sum_congr rfl fun k _ ↦ (sq_abs (x k)).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (x k)

/-- Cauchy–Schwarz inequality relating `l1Norm` and `l2Norm` on `Fin n → ℝ` for any
$n : \mathbb{N}$: $\|x\|_1 \le \sqrt{n}\,\|x\|_2$. -/
theorem l1Norm_le_sqrt_mul_l2Norm {n : ℕ} (x : Fin n → ℝ) :
    l1Norm x ≤ Real.sqrt n * l2Norm x := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ |x k|)
  have hsq : ∑ k : Fin n, |x k| ^ 2 = ∑ k : Fin n, x k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ sq_abs (x k)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsq] at hcs
  have h_le : l1Norm x ≤ Real.sqrt n * l2Norm x := by
    have h1 : (l1Norm x) ^ 2 ≤ (Real.sqrt n * l2Norm x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), l2Norm,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hcs
    have h2 : |l1Norm x| ≤ |Real.sqrt n * l2Norm x| := sq_le_sq.mp h1
    rwa [abs_of_nonneg (l1Norm_nonneg x), abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg n)
      (l2Norm_nonneg x))] at h2
  exact h_le

/-- For any $n : \mathbb{N}$ and $x : \mathrm{Fin}\,n \to \mathbb{R}$, the sup norm is bounded
above by the $\ell^1$ norm: `‖x‖ ≤ l1Norm x`. -/
theorem norm_le_l1Norm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ l1Norm x := by
  rw [pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)]
  exact fun k ↦ (by rw [Real.norm_eq_abs, l1Norm]; exact
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ k))

/-- For any $n : \mathbb{N}$ and $x : \mathrm{Fin}\,n \to \mathbb{R}$, `l1Norm x` is bounded
above by $n \|x\|_\infty$. -/
theorem l1Norm_le_card_mul_norm {n : ℕ} (x : Fin n → ℝ) : l1Norm x ≤ (n : ℝ) * ‖x‖ := by
  calc l1Norm x = ∑ k : Fin n, ‖x k‖ := by simp [l1Norm, Real.norm_eq_abs]
    _ ≤ ∑ _k : Fin n, ‖x‖ := Finset.sum_le_sum fun k _ ↦ norm_le_pi_norm x k
    _ = (n : ℝ) * ‖x‖ := by simp

/-- For any $n : \mathbb{N}$ and $x : \mathrm{Fin}\,n \to \mathbb{R}$, the sup norm is bounded
above by the $\ell^2$ norm: `‖x‖ ≤ l2Norm x`. -/
theorem norm_le_l2Norm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ l2Norm x := by
  rw [pi_norm_le_iff_of_nonneg (l2Norm_nonneg x)]
  intro k; rw [Real.norm_eq_abs, l2Norm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ k))

/-- For any $n : \mathbb{N}$ and $x : \mathrm{Fin}\,n \to \mathbb{R}$, `l2Norm x` is bounded
above by $\sqrt{n}\,\|x\|_\infty$. -/
theorem l2Norm_le_sqrt_mul_norm {n : ℕ} (x : Fin n → ℝ) : l2Norm x ≤ Real.sqrt n * ‖x‖ := by
  rw [l2Norm, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg x), ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ k : Fin n, x k ^ 2 ≤ ∑ _k : Fin n, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk : |x k| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x k
        rw [← sq_abs (x k), ← sq_abs ‖x‖]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg x)] using hk)
    _ = (n : ℝ) * ‖x‖ ^ 2 := by simp

/-- Positive-sum linear independence of a finite family $v : \mathrm{Fin}\,n \to X$
($n : \mathbb{N}$) in a real normed space $X$: whenever $\sum_i |\lambda_i| > 0$,
$\|\sum_i \lambda_i v_i\| > 0$. -/
def IsLinearIndependentFamily {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (v : Fin n → X) : Prop :=
  ∀ l : Fin n → ℝ, 0 < ∑ i, |l i| → 0 < ‖∑ i, l i • v i‖

/-- Definitional unfolding of `IsLinearIndependentFamily`. -/
theorem isLinearIndependentFamily_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (v : Fin n → X) :
    IsLinearIndependentFamily v ↔ ∀ l : Fin n → ℝ, 0 < ∑ i, |l i| → 0 < ‖∑ i, l i • v i‖ := Iff.rfl

/-- In a real normed space $X$, positive-sum linear independence of
$v : \mathrm{Fin}\,n \to X$ ($n : \mathbb{N}$) implies the standard zero-sum condition:
$\sum_i \lambda_i v_i = 0$ forces $\lambda_i = 0$ for all $i$. -/
theorem IsLinearIndependentFamily.eq_zero_of_sum_smul_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {v : Fin n → X} (hv : IsLinearIndependentFamily v)
    {l : Fin n → ℝ} (hl : ∑ i, l i • v i = 0) : ∀ i, l i = 0 := fun i ↦ by
  by_contra hi
  have hpos : 0 < ∑ j, |l j| := lt_of_lt_of_le (abs_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (l j)) (Finset.mem_univ i))
  have hnorm : 0 < ‖∑ j, l j • v j‖ := hv l hpos
  simp [hl] at hnorm

/-- In a real normed space $X$, positive-sum linear independence of
$v : \mathrm{Fin}\,n \to X$ ($n : \mathbb{N}$) is equivalent to `LinearIndependent ℝ v`. -/
theorem isLinearIndependentFamily_iff_linearIndependent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (v : Fin n → X) :
    IsLinearIndependentFamily v ↔ LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hv l hl i ↦ hv.eq_zero_of_sum_smul_eq_zero hl i, fun hv l hl ↦ ?_⟩
  rw [norm_pos_iff]
  intro hzero; have hzero' : ∀ i, l i = 0 := hv l hzero; simp [hzero'] at hl

/-- For any $n : \mathbb{N}$, the standard basis family `stdBasis n` in `Fin n → ℝ` is
positively linearly independent (`IsLinearIndependentFamily`). -/
theorem isLinearIndependentFamily_stdBasis (n : ℕ) : IsLinearIndependentFamily (stdBasis n) :=
  (isLinearIndependentFamily_iff_linearIndependent (stdBasis n)).mpr (linearIndependent_stdBasis n)

end Section1

/-! ### Section 2 (Part 1): Affine hulls, convex hulls, and affine independence -/

section AffineAndConvexHulls

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- In a real vector space $X$, $x$ is an affine combination of a finite family
$a : \mathrm{Fin}\,k \to X$ ($k : \mathbb{N}$), i.e., $x = \sum_i \lambda_i a_i$ with
$\sum_i \lambda_i = 1$. -/
def IsAffineCombination {k : ℕ} (a : Fin k → X) (x : X) : Prop :=
  ∃ l : Fin k → ℝ, (∑ i, l i = 1) ∧ x = ∑ i, l i • a i

/-- Definitional unfolding of `IsAffineCombination`. -/
theorem isAffineCombination_def {k : ℕ} (a : Fin k → X) (x : X) :
    IsAffineCombination a x ↔ ∃ l : Fin k → ℝ, (∑ i, l i = 1) ∧ x = ∑ i, l i • a i := Iff.rfl

/-- In a real vector space $X$, $x$ is a convex combination of a finite family
$a : \mathrm{Fin}\,k \to X$ ($k : \mathbb{N}$), i.e., $x = \sum_i \lambda_i a_i$ with
$\lambda_i \ge 0$ and $\sum_i \lambda_i = 1$. -/
def IsConvexCombination {k : ℕ} (a : Fin k → X) (x : X) : Prop :=
  ∃ l : Fin k → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i = 1) ∧ x = ∑ i, l i • a i

/-- Definitional unfolding of `IsConvexCombination`. -/
theorem isConvexCombination_def {k : ℕ} (a : Fin k → X) (x : X) :
    IsConvexCombination a x ↔
      ∃ l : Fin k → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i = 1) ∧ x = ∑ i, l i • a i := Iff.rfl

/-- The affine hull of a subset $S \subseteq X$ in a real vector space $X$, defined as the set of
all finite affine combinations of elements of $S$. -/
def affHull (S : Set X) : Set X :=
  {x | ∃ (k : ℕ) (a : Fin k → X) (l : Fin k → ℝ),
    (∀ i, a i ∈ S) ∧ (∑ i, l i = 1) ∧ x = ∑ i, l i • a i}

/-- Definitional unfolding of `affHull`. -/
theorem affHull_def (S : Set X) :
    affHull S = {x | ∃ (k : ℕ) (a : Fin k → X) (l : Fin k → ℝ),
      (∀ i, a i ∈ S) ∧ (∑ i, l i = 1) ∧ x = ∑ i, l i • a i} := rfl

/-- The convex hull of a subset $S \subseteq X$ in a real vector space $X$, defined as the set of
all finite convex combinations of elements of $S$. -/
def convHull (S : Set X) : Set X :=
  {x | ∃ (k : ℕ) (a : Fin k → X) (l : Fin k → ℝ),
    (∀ i, a i ∈ S) ∧ (∀ i, 0 ≤ l i) ∧ (∑ i, l i = 1) ∧ x = ∑ i, l i • a i}

/-- Definitional unfolding of `convHull`. -/
theorem convHull_def (S : Set X) :
    convHull S = {x | ∃ (k : ℕ) (a : Fin k → X) (l : Fin k → ℝ),
      (∀ i, a i ∈ S) ∧ (∀ i, 0 ≤ l i) ∧ (∑ i, l i = 1) ∧ x = ∑ i, l i • a i} := rfl

/-- For any subset $S \subseteq X$ of a real vector space $X$, `affHull S` coincides with the
carrier of Mathlib's `affineSpan ℝ S`. -/
@[simp] theorem affHull_eq_affineSpan (S : Set X) : affHull S = (affineSpan ℝ S : Set X) := by
  ext x; constructor
  · rintro ⟨k, a, l, haS, hl, rfl⟩
    rw [← Finset.univ.affineCombination_eq_linear_combination a l hl]
    exact affineSpan_mono ℝ (Set.range_subset_iff.mpr haS) (affineCombination_mem_affineSpan hl a)
  · intro hx
    rw [show S = Set.range ((↑) : S → X) from by simp] at hx
    obtain ⟨s, w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan hx
    let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
    refine ⟨Fintype.card s, fun i ↦ (e.symm i).1.1, fun i ↦ w (e.symm i).1,
      fun i ↦ (e.symm i).1.2, ?_, ?_⟩
    · rw [Fintype.sum_equiv e.symm _ (fun z : s ↦ w z.1) (fun _ ↦ rfl)]
      simpa [← Finset.sum_attach s] using hw
    · rw [Finset.affineCombination_eq_linear_combination s ((↑) : S → X) w hw,
        Fintype.sum_equiv e.symm _ (fun z : s ↦ w z.1 • z.1.1) (fun _ ↦ rfl)]
      simpa using (Finset.sum_attach s (fun z : S ↦ w z • z.1)).symm

/-- For any subset $S \subseteq X$ of a real vector space $X$, `convHull S` coincides with
Mathlib's `convexHull ℝ S`. -/
@[simp] theorem convHull_eq_convexHull (S : Set X) : convHull S = convexHull ℝ S := by
  ext x; rw [mem_convexHull_iff_exists_fintype]; constructor
  · rintro ⟨k, a, l, haS, hl0, hl1, rfl⟩; exact ⟨Fin k, inferInstance, l, a, hl0, hl1, haS, rfl⟩
  · rintro ⟨ι, _, w, z, hw0, hw1, hzS, rfl⟩
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ⟨Fintype.card ι, z ∘ e.symm, w ∘ e.symm, fun i ↦ hzS _, fun i ↦ hw0 _,
      (Fintype.sum_equiv e.symm (w ∘ e.symm) w (fun _ ↦ rfl)).trans hw1,
      (Fintype.sum_equiv e.symm (fun i ↦ w (e.symm i) • z (e.symm i))
        (fun i ↦ w i • z i) (fun _ ↦ rfl)).symm⟩

/-- Every subset $S \subseteq X$ of a real vector space $X$ is contained in its affine hull
`affHull S`. -/
theorem subset_affHull {S : Set X} : S ⊆ affHull S := by
  rw [affHull_eq_affineSpan]; exact subset_affineSpan ℝ S

/-- Every subset $S \subseteq X$ of a real vector space $X$ is contained in its convex hull
`convHull S`. -/
theorem subset_convHull {S : Set X} : S ⊆ convHull S := by
  rw [convHull_eq_convexHull]; exact subset_convexHull ℝ S

/-- For any subset $S \subseteq X$ of a real vector space $X$, the convex hull `convHull S` is
contained in the affine hull `affHull S`. -/
theorem convHull_subset_affHull (S : Set X) : convHull S ⊆ affHull S := by
  rw [convHull_eq_convexHull, affHull_eq_affineSpan]; exact convexHull_subset_affineSpan S

/-- In a real vector space $X$, an affine combination $\alpha x + (1 - \alpha) y$ of two affine
combinations $x$ (of $b : \mathrm{Fin}\,m \to X$) and $y$ (of $c : \mathrm{Fin}\,k \to X$) is an
affine combination of the concatenated family `Fin.append b c`. -/
theorem isAffineCombination_pair_of_isAffineCombination {m k : ℕ} {b : Fin m → X}
    {c : Fin k → X} {x y : X} (hx : IsAffineCombination b x) (hy : IsAffineCombination c y)
    (α : ℝ) : IsAffineCombination (Fin.append b c) (α • x + (1 - α) • y) := by
  obtain ⟨ξ, hξ, rfl⟩ := hx; obtain ⟨η, hη, rfl⟩ := hy
  refine ⟨Fin.append (fun i ↦ α * ξ i) (fun j ↦ (1 - α) * η j), ?_, ?_⟩
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.mul_sum, hξ, hη,
      mul_one]; ring
  · simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

/-- In a real vector space $X$, an affine combination of finitely many affine combinations
(indexed by `Fin m` and `Fin (k j)`) is an affine combination of the reindexed flattened family
over `Fin N`. -/
theorem isAffineCombination_of_isAffineCombination {m : ℕ} {k : Fin m → ℕ}
    {b : ∀ j, Fin (k j) → X} {y : Fin m → X}
    (hy : ∀ j, IsAffineCombination (b j) (y j)) {x : X} (hx : IsAffineCombination y x) :
    ∃ (N : ℕ) (e : (Σ j, Fin (k j)) ≃ Fin N),
      IsAffineCombination (fun p ↦ b (e.symm p).1 (e.symm p).2) x := by
  classical
  choose l hl_sum hl_eq using hy; obtain ⟨ξ, hξ_sum, rfl⟩ := hx
  let N := Fintype.card (Σ j, Fin (k j))
  let e : (Σ j, Fin (k j)) ≃ Fin N := Fintype.equivFin (Σ j, Fin (k j))
  refine ⟨N, e, fun p ↦ ξ (e.symm p).1 * l (e.symm p).1 (e.symm p).2, ?_, ?_⟩
  · rw [Fintype.sum_equiv e.symm _ (fun q : Σ j, Fin (k j) ↦ ξ q.1 * l q.1 q.2) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, hl_sum, mul_one, hξ_sum]
  · rw [Fintype.sum_equiv e.symm _
      (fun q : Σ j, Fin (k j) ↦ (ξ q.1 * l q.1 q.2) • b q.1 q.2) (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hl_eq j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm

/-- Idempotence of the affine hull for any subset $S \subseteq X$ of a real vector space $X$:
`affHull (affHull S) = affHull S`. -/
theorem affHull_affHull (S : Set X) : affHull (affHull S) = affHull S := by
  simp [affHull_eq_affineSpan]

/-- For any subset $S \subseteq X$ of a real vector space $X$, the affine hull of the convex
hull equals the affine hull: `affHull (convHull S) = affHull S`. -/
theorem affHull_convHull (S : Set X) : affHull (convHull S) = affHull S := by
  simp [affHull_eq_affineSpan, convHull_eq_convexHull, affineSpan_convexHull]

end AffineAndConvexHulls

section AffineIndependence

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Affine independence of a family $a_0, \dots, a_n$ ($n : \mathbb{N}$) in a real vector space
$X$: the $n$ difference vectors $a_k - a_n$ ($0 \le k < n$) are linearly independent over
$\mathbb{R}$. -/
def IsAffinelyIndependent {n : ℕ} (a : Fin (n + 1) → X) : Prop :=
  LinearIndependent ℝ (fun k : Fin n ↦ a k.castSucc - a (Fin.last n))

/-- Definitional unfolding of `IsAffinelyIndependent`. -/
theorem isAffinelyIndependent_def {n : ℕ} (a : Fin (n + 1) → X) :
    IsAffinelyIndependent a ↔
      LinearIndependent ℝ (fun k : Fin n ↦ a k.castSucc - a (Fin.last n)) := Iff.rfl

/-- For any $n : \mathbb{N}$ and family $a : \mathrm{Fin}\,(n + 1) \to X$ in a real vector space
$X$, `IsAffinelyIndependent a` is equivalent to Mathlib's `AffineIndependent ℝ a`. -/
@[simp] theorem isAffinelyIndependent_iff_affineIndependent {n : ℕ} (a : Fin (n + 1) → X) :
    IsAffinelyIndependent a ↔ AffineIndependent ℝ a := by
  rw [isAffinelyIndependent_def, affineIndependent_iff_linearIndependent_vsub ℝ a (Fin.last n)]
  have heq : (fun k : Fin n ↦ a k.castSucc - a (Fin.last n)) =
      (fun k : { i : Fin (n + 1) // i ≠ Fin.last n } ↦ a k.1 -ᵥ a (Fin.last n)) ∘
        finSuccAboveEquiv (Fin.last n) := by
    ext k; simp [finSuccAboveEquiv_apply, Fin.succAbove_last, vsub_eq_sub]
  rw [heq, linearIndependent_equiv]

/-- For any family $a : \mathrm{Fin}\,(n + 1) \to X$ ($n : \mathbb{N}$) in a real vector space
$X$ and any base index $j : \mathrm{Fin}\,(n + 1)$, `IsAffinelyIndependent a` is equivalent to
linear independence over $\mathbb{R}$ of the difference vectors $a_k - a_j$ ($k \ne j$). -/
theorem isAffinelyIndependent_iff_linearIndependent_sub {n : ℕ} (a : Fin (n + 1) → X)
    (j : Fin (n + 1)) :
    IsAffinelyIndependent a ↔
      LinearIndependent ℝ (fun k : { i : Fin (n + 1) // i ≠ j } ↦ a k.1 - a j) := by
  rw [isAffinelyIndependent_iff_affineIndependent,
    affineIndependent_iff_linearIndependent_vsub ℝ a j]
  rfl

/-- In a real vector space $X$, for any $n : \mathbb{N}$, family $a_0, \dots, a_n \in X$, and
scalars $\lambda, \mu : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ with
$\sum_{k=0}^n \lambda_k = 1 = \sum_{k=0}^n \mu_k$, we have
$\sum_{k=0}^n \lambda_k a_k - \sum_{k=0}^n \mu_k a_k =
\sum_{0 \le k < n} (\lambda_k - \mu_k)(a_k - a_n)$. -/
theorem sum_sub_sum_eq_sum_sub_last {n : ℕ} (a : Fin (n + 1) → X) {l m : Fin (n + 1) → ℝ}
    (hl : ∑ k, l k = 1) (hm : ∑ k, m k = 1) :
    ∑ k, l k • a k - ∑ k, m k • a k =
      ∑ k : Fin n, (l k.castSucc - m k.castSucc) • (a k.castSucc - a (Fin.last n)) := by
  have hl_last : l (Fin.last n) = 1 - ∑ k : Fin n, l k.castSucc := by
    rw [Fin.sum_univ_castSucc] at hl; linarith
  have hm_last : m (Fin.last n) = 1 - ∑ k : Fin n, m k.castSucc := by
    rw [Fin.sum_univ_castSucc] at hm; linarith
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hl_last, hm_last]
  simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]; abel

/-- In a real vector space $X$, if $a : \mathrm{Fin}\,(n + 1) \to X$ ($n : \mathbb{N}$) is
affinely independent and $\lambda \ne \mu$ satisfy $\sum_k \lambda_k = 1 = \sum_k \mu_k$, then
$\sum_k \lambda_k a_k \ne \sum_k \mu_k a_k$. -/
theorem sum_smul_ne_of_ne_of_sum_eq_one {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l m : Fin (n + 1) → ℝ} (hlm : l ≠ m)
    (hl : ∑ k, l k = 1) (hm : ∑ k, m k = 1) :
    ∑ k, l k • a k ≠ ∑ k, m k • a k := by
  intro heq; apply hlm; ext k
  have hdiff : ∑ i : Fin n, (l i.castSucc - m i.castSucc) • (a i.castSucc - a (Fin.last n)) =
      0 := by rw [← sum_sub_sum_eq_sum_sub_last a hl hm, heq, sub_self]
  have hcast : ∀ i : Fin n, l i.castSucc = m i.castSucc := fun i ↦ sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp ha (fun j ↦ l j.castSucc - m j.castSucc) hdiff i)
  refine Fin.lastCases ?_ hcast k
  rw [Fin.sum_univ_castSucc] at hl hm
  have hsum_eq : ∑ i : Fin n, l i.castSucc = ∑ i : Fin n, m i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ hcast i
  linarith

/-- In a real vector space $X$, if $a : \mathrm{Fin}\,(n + 1) \to X$ ($n : \mathbb{N}$) is
affinely independent, then every $x \in \mathrm{aff}(\mathrm{range}\,a)$ has unique barycentric
coordinates $\lambda : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ satisfying $\sum_k \lambda_k = 1$
and $x = \sum_k \lambda_k a_k$. -/
theorem existsUnique_barycentricCoords_of_mem_affHull {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {x : X} (hx : x ∈ affHull (Set.range a)) :
    ∃! l : Fin (n + 1) → ℝ, (∑ k, l k = 1) ∧ x = ∑ k, l k • a k := by
  rw [affHull_eq_affineSpan] at hx
  obtain ⟨l, hl, hxl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
  rw [Finset.univ.affineCombination_eq_linear_combination a l hl] at hxl
  refine ⟨l, ⟨hl, hxl⟩, fun m ⟨hm, hxm⟩ ↦ by_contra fun hne ↦
    sum_smul_ne_of_ne_of_sum_eq_one ha hne hm hl (hxm.symm.trans hxl)⟩

/-- In a real vector space $X$, if $a : \mathrm{Fin}\,(n + 1) \to X$ ($n : \mathbb{N}$) is
affinely independent, $\sum_j \lambda_j = 1$, $x = \sum_j \lambda_j a_j$, and $\lambda_k \ne 1$
for some $k : \mathrm{Fin}\,(n + 1)$, then $x \ne a_k$. -/
theorem sum_smul_ne_vertex_of_coord_ne_one {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : ∑ j, l j = 1)
    {x : X} (hx : x = ∑ j, l j • a j) {k : Fin (n + 1)} (hlk : l k ≠ 1) : x ≠ a k := by
  let m : Fin (n + 1) → ℝ := Pi.single k 1
  have hlm : l ≠ m := fun h ↦ hlk (by simpa [m] using congrFun h k)
  rw [hx, show a k = ∑ j, m j • a j from by simp [m]]
  exact sum_smul_ne_of_ne_of_sum_eq_one ha hlm hl (by simp [m])

end AffineIndependence

section NormedAffineIndependence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For an affinely independent family $a : \mathrm{Fin}\,(n + 1) \to X$ ($n : \mathbb{N}$) in a
real normed space $X$ and any $\varepsilon > 0$, there exists $\delta > 0$ such that for all
$\xi, \eta : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ with $\sum_k \xi_k = 1 = \sum_k \eta_k$:
(i) $\|\sum_k \xi_k a_k - \sum_k \eta_k a_k\| < \delta$ implies
$\sum_k |\xi_k - \eta_k| < \varepsilon$, and
(ii) $\sum_{0 \le k < n} |\xi_k - \eta_k| < \delta$ implies
$\|\sum_k \xi_k a_k - \sum_k \eta_k a_k\| < \varepsilon$. -/
theorem exists_delta_l1Norm_and_norm_sub {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,
      (∀ ξ η : Fin (n + 1) → ℝ, ∑ k, ξ k = 1 → ∑ k, η k = 1 →
        ‖∑ k, ξ k • a k - ∑ k, η k • a k‖ < δ → ∑ k, |ξ k - η k| < ε) ∧
      (∀ ξ η : Fin (n + 1) → ℝ, ∑ k, ξ k = 1 → ∑ k, η k = 1 →
        ∑ k : Fin n, |ξ k.castSucc - η k.castSucc| < δ →
        ‖∑ k, ξ k • a k - ∑ k, η k • a k‖ < ε) := by
  let u : (Fin n → ℝ) →ₗ[ℝ] X :=
    { toFun := fun z ↦ ∑ k : Fin n, z k • (a k.castSucc - a (Fin.last n))
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hu_inj : LinearMap.ker u = ⊥ := LinearMap.ker_eq_bot.mpr (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz; ext k; exact Fintype.linearIndependent_iff.mp ha z hz k)
  obtain ⟨K, _, hK⟩ := u.exists_antilipschitzWith hu_inj
  let uC : (Fin n → ℝ) →L[ℝ] X := u.toContinuousLinearMap
  let C1 : ℝ := max ((n : ℝ) * (K : ℝ)) 1
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C2 : ℝ := max ‖uC‖ 1
  have hC2_pos : 0 < C2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨min (ε / (2 * C1)) (ε / C2), lt_min (div_pos hε (by positivity)) (div_pos hε hC2_pos),
    ?_, ?_⟩
  · intro ξ η hξ hη hxy
    have hxy1 : ‖∑ k, ξ k • a k - ∑ k, η k • a k‖ < ε / (2 * C1) :=
      lt_of_lt_of_le hxy (min_le_left _ _)
    let z : Fin n → ℝ := fun k ↦ ξ k.castSucc - η k.castSucc
    have hdiff : ∑ k, ξ k • a k - ∑ k, η k • a k = u z := by
      simpa [u, z] using sum_sub_sum_eq_sum_sub_last a hξ hη
    have hz_norm : ‖z‖ ≤ (K : ℝ) * ‖u z‖ := by simpa [dist_zero_right] using hK.le_mul_dist z 0
    have hz_half : ∑ k : Fin n, |z k| < ε / 2 := by
      calc ∑ k : Fin n, |z k| = l1Norm z := rfl
        _ ≤ (n : ℝ) * ‖z‖ := l1Norm_le_card_mul_norm z
        _ ≤ ((n : ℝ) * (K : ℝ)) * ‖u z‖ := by rw [mul_assoc]; gcongr
        _ ≤ C1 * ‖u z‖ := by gcongr; exact le_max_left _ _
        _ < C1 * (ε / (2 * C1)) := by gcongr; rwa [← hdiff]
        _ = ε / 2 := by field_simp [hC1_pos.ne']
    have hlast : |ξ (Fin.last n) - η (Fin.last n)| < ε / 2 := by
      have hsum_last : ξ (Fin.last n) - η (Fin.last n) = -∑ k : Fin n, z k := by
        rw [Fin.sum_univ_castSucc] at hξ hη; simp only [z, Finset.sum_sub_distrib]; linarith
      rw [hsum_last, abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hz_half
    rw [Fin.sum_univ_castSucc]; linarith
  · intro ξ η hξ hη hsum
    have hsum2 : ∑ k : Fin n, |ξ k.castSucc - η k.castSucc| < ε / C2 :=
      lt_of_lt_of_le hsum (min_le_right _ _)
    let z : Fin n → ℝ := fun k ↦ ξ k.castSucc - η k.castSucc
    have hdiff : ∑ k, ξ k • a k - ∑ k, η k • a k = u z := by
      simpa [u, z] using sum_sub_sum_eq_sum_sub_last a hξ hη
    calc ‖∑ k, ξ k • a k - ∑ k, η k • a k‖ = ‖uC z‖ := by simp [uC, hdiff]
      _ ≤ ‖uC‖ * ‖z‖ := uC.le_opNorm z
      _ ≤ C2 * ‖z‖ := by gcongr; exact le_max_left _ _
      _ ≤ C2 * l1Norm z := by gcongr; exact norm_le_l1Norm z
      _ < C2 * (ε / C2) := by gcongr; exact hsum2
      _ = ε := by field_simp [hC2_pos.ne']

/-- If $a : \mathrm{Fin}\,(n + 1) \to X$ ($n : \mathbb{N}$) is affinely independent in a real
normed space $X$, $\lambda : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ satisfies $\lambda_j \ge 0$
for all $j$ and $\sum_j \lambda_j = 1$, $v = \sum_j \lambda_j a_j$, and $v \ne a_k$ for some
$k : \mathrm{Fin}\,(n + 1)$, then $\lambda_k < 1$. -/
theorem coord_lt_one_of_mem_stdSimplex_ne_vertex {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl0 : ∀ j, 0 ≤ l j)
    (hl1 : ∑ j, l j = 1) {v : X} (hv : v = ∑ j, l j • a j) {k : Fin (n + 1)}
    (hvk : v ≠ a k) : l k < 1 := by
  obtain ⟨δ, hδ_pos, _, hδ2⟩ := exists_delta_l1Norm_and_norm_sub ha (norm_sub_pos_iff.mpr hvk)
  let μ : Fin (n + 1) → ℝ := Pi.single k 1
  have hle : l k ≤ 1 := hl1 ▸ Finset.single_le_sum (fun j _ ↦ hl0 j) (Finset.mem_univ k)
  by_contra hnot
  have hlk1 : l k = 1 := le_antisymm hle (not_lt.mp hnot)
  have hzero : ∀ j ∈ Finset.univ.erase k, l j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hl0 j).mp (by
      have := Finset.add_sum_erase Finset.univ l (Finset.mem_univ k); linarith)
  have hsum_diff : ∑ j : Fin n, |l j.castSucc - μ j.castSucc| < δ := by
    have hzero_all : ∀ j : Fin (n + 1), l j - μ j = 0 := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp [μ, hlk1]
      · simp [μ, hj, hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
    simpa [hzero_all] using hδ_pos
  have hlt := hδ2 l μ hl1 (by simp [μ]) hsum_diff
  rw [← hv, show ∑ j, μ j • a j = a k from by simp [μ]] at hlt
  exact lt_irrefl _ hlt

end NormedAffineIndependence

end Papers.arxiv_2509_20633
